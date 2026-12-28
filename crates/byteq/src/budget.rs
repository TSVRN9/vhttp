//! `Budget` (9b4 D3, spec §6.3): a linear ghost count of work units. A cost carrier takes `Tracked<&mut Budget>`,
//! ticks each unit it charges itself, passes the same budget to every cost callee, and ensures that its returned cost
//! equals what it took from the budget; every loop and recursion in it decreases `n()`. The field is private and the
//! struct is neither `Copy` nor `Clone`, so outside this module a budget is only ever lowered by the exec `tick`.
//!
//! The budget also counts the bytes asked of the allocator, upwards from 0: `asked()` grows by `ask`,
//! which a fn that allocates calls with its buffer's size. Nothing lowers it, so it bounds the bytes held at any moment
//! beyond those held when the budget was made. A fn that says nothing about it leaves it unknown to its caller.
//!
//! Minting (ruling 7): `mint` is `#[cfg(feature = "root")]`, the only way to make a budget; a budget-less caller has no
//! way to fund a cost fn (phase mint deleted the pre-D3 minting wrappers and `mint_transit`).
use vstd::prelude::*;

verus! {

pub tracked struct Budget {
    /// Only spec and proof code reads it, which a plain `cargo build` erases.
    #[allow(dead_code)]
    ghost n: nat,
    /// The bytes asked. A field of its own, so that a fn that spends no units can be lent the count alone
    /// (`Tracked(Budget::lend_meter(bud))`): a parser counts what it copies and takes no Budget.
    meter: Meter,
}

/// A Budget's count of the bytes asked of the allocator. Only `mint` makes one, inside a Budget.
pub tracked struct Meter {
    #[allow(dead_code)]
    ghost asked: nat,
}

impl Meter {
    pub closed spec fn count(&self) -> nat {
        self.asked
    }

    /// Counts `k` bytes (byteq's constructors: `room::copy_counted`).
    pub(crate) proof fn meter_note(tracked &mut self, k: nat)
        ensures
            final(self).count() == old(self).count() + k,
    {
        self.asked = self.asked + k;
    }
}

/// Bytes that a Budget counted and that no buffer was made of yet: only `Budget::room` makes one, and a constructor of `room` takes it.
pub tracked struct Room {
    /// Only spec and proof code reads it.
    #[allow(dead_code)]
    ghost bytes: nat,
}

impl Room {
    pub closed spec fn bytes(&self) -> nat {
        self.bytes
    }

    /// For byteq's other meter (`live::Live::lend`), which counts before it calls this.
    pub(crate) proof fn counted(k: nat) -> (tracked r: Room)
        ensures
            r.bytes() == k,
    {
        Room { bytes: k }
    }

    /// Gives up `k` of the bytes, for one buffer of `k`.
    pub proof fn room_take(tracked &mut self, k: nat)
        requires
            k <= old(self).bytes(),
        ensures
            final(self).bytes() == old(self).bytes() - k,
    {
        self.bytes = (self.bytes - k) as nat;
    }
}

impl Budget {
    /// The units left.
    pub closed spec fn n(&self) -> nat {
        self.n
    }

    /// The bytes asked of the allocator since the budget was made.
    pub closed spec fn asked(&self) -> nat {
        self.meter.count()
    }

    /// Lends the count of bytes alone.
    pub proof fn lend_meter(tracked &mut self) -> (tracked m: &mut Meter)
        ensures
            m.count() == old(self).asked(),
            final(self).asked() == final(m).count(),
            final(self).n() == old(self).n(),
    {
        &mut self.meter
    }

    /// Counts `k` bytes asked of the allocator.
    pub proof fn ask(tracked &mut self, k: nat)
        ensures
            final(self).n() == old(self).n(),
            final(self).asked() == old(self).asked() + k,
    {
        Meter::meter_note(&mut self.meter, k);
    }

    /// Counts `k` bytes asked of the allocator, and gives the leave to ask for them once.
    pub proof fn room(tracked &mut self, k: nat) -> (tracked r: Room)
        ensures
            final(self).n() == old(self).n(),
            final(self).asked() == old(self).asked() + k,
            r.bytes() == k,
    {
        Meter::meter_note(&mut self.meter, k);
        Room { bytes: k }
    }

    /// Counts a buffer of `c` slots of `s` bytes, made after `a` and paid by at least `c` units since.
    pub proof fn ask_slots(tracked &mut self, a: Budget, c: nat, s: nat)
        requires
            old(self).n() + c <= a.n(),
            old(self).asked() == a.asked(),
        ensures
            final(self).n() == old(self).n(),
            final(self).asked() == old(self).asked() + c * s,
            forall|z: nat| z >= s ==> #[trigger] owed(*final(self), z) <= owed(a, z),
    {
        Meter::meter_note(&mut self.meter, c * s);
        assert forall|z: nat| z >= s implies #[trigger] owed(*self, z) <= owed(a, z) by {
            assert(c * s <= c * z) by (nonlinear_arith)
                requires
                    s <= z,
            ;
            lemma_owed_k(a, *self, c, z);
        }
    }
}

/// The bytes asked so far and `z` more for each unit left. A fn that asks at most `z` bytes per unit it spends never
/// raises it, and that chains over calls with no multiplication.
pub closed spec fn owed(b: Budget, z: nat) -> nat {
    b.asked() + z * b.n()
}

/// `k` buffers of `z` bytes, and at least `k` units spent.
pub proof fn lemma_owed_k(a: Budget, b: Budget, k: nat, z: nat)
    requires
        b.n() + k <= a.n(),
        b.asked() <= a.asked() + k * z,
    ensures
        owed(b, z) <= owed(a, z),
{
    assert(k * z + z * b.n() <= z * a.n()) by (nonlinear_arith)
        requires
            b.n() + k <= a.n(),
    ;
}

/// `lemma_owed_k` for every size from `s` up.
pub proof fn lemma_owed_up(a: Budget, b: Budget, k: nat, s: nat)
    requires
        b.n() + k <= a.n(),
        b.asked() <= a.asked() + k * s,
    ensures
        forall|z: nat| z >= s ==> #[trigger] owed(b, z) <= owed(a, z),
{
    assert forall|z: nat| z >= s implies #[trigger] owed(b, z) <= owed(a, z) by {
        assert(k * s <= k * z) by (nonlinear_arith)
            requires
                s <= z,
        ;
        lemma_owed_k(a, b, k, z);
    }
}

/// Charges `k` units (spec §6.3): a no-op at run time and the only way to lower a budget, so each unit consumed is a call
/// in MIR whose amount is an exec value. A site whose charge can be 0 branches around the call.
pub fn tick(Tracked(b): Tracked<&mut Budget>, k: u64)
    requires
        1 <= k,
        k <= old(b).n(),
    ensures
        final(b).n() == old(b).n() - k,
        final(b).asked() == old(b).asked(),
        forall|z: nat| #[trigger] owed(*final(b), z) <= owed(*old(b), z),
{
    proof {
        let ghost b0 = *b;
        b.n = (b.n - k) as nat;
        assert forall|z: nat| #[trigger] owed(*b, z) <= owed(b0, z) by {
            lemma_owed_k(b0, *b, 0, z);
        }
    }
}

/// A fresh budget of `n` units (spec §6.3). Only under the `root` feature, which no crate enables yet: the first root
/// caller (the shell's turn, the tests' entry points) adds it.
#[cfg(feature = "root")]
pub fn mint(n: Ghost<nat>) -> (r: Tracked<Budget>)
    ensures
        r@.n() == n@,
        r@.asked() == 0,
{
    let tracked b = Budget { n: n@, meter: Meter { asked: 0 } };
    Tracked(b)
}

} // verus!
