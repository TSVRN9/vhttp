//! `Arena` (F-H3 H3-1, ruling R1): a byte store of at most `ARENA_MAX` bytes in chunks of `ARENA_CHUNK`, each an
//! exact `CapVec<u8>`, so a push never moves a byte and no allocation is ever larger than one chunk. The outer
//! `CapVec` of `ARENA_CHUNKS` slots is allocated at the first push. Costs (ruling R8: an allocation is charged at its
//! zero-fill): a push 3, a chunk opened `1 + ARENA_CHUNK`, the outer list `1 + ARENA_CHUNKS` once; `arena_cost` sums
//! them over a run of pushes, and `lemma_arena_cost` bounds a run of `k` pushes by `5·k + c_arena_call()`. An arena
//! holds at most `ARENA_CHUNKS + 1` allocations and no element owns one, so dropping it is the constant
//! `c_arena_drop()`.
#[cfg(verus_keep_ghost)]
use crate::budget::owed;
#[cfg(verus_keep_ghost)]
use crate::capvec::slot_bytes;
use crate::budget::{tick, Budget};
use crate::capvec::CapVec;
use vstd::prelude::*;

verus! {

pub const ARENA_CHUNK: usize = 1024;

pub const ARENA_CHUNKS: usize = 33;

/// `ARENA_CHUNK · ARENA_CHUNKS`: 32 KiB of decoded bytes and one chunk more.
pub const ARENA_MAX: usize = 33792;

/// The requested bytes of one outer slot, a `Slot<CapVec<u8>>` (a `Vec<u8>` and a length; `tests/arena.rs` checks it).
pub const ARENA_SLOT_BYTES: usize = 32;

/// The most bytes a unit of the Budget asks for here: an outer slot (at most `ARENA_SLOT_BYTES`, rustc checks it below) or a
/// chunk's octet.
pub open spec fn arena_z() -> nat {
    if crate::capvec::slot_bytes::<CapVec<u8>>() > 1 {
        crate::capvec::slot_bytes::<CapVec<u8>>()
    } else {
        1
    }
}

pub struct Arena {
    outer: CapVec<CapVec<u8>>,
    len: usize,
}

impl View for Arena {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        Seq::new(self.len as nat, |i: int| self.outer@[i / (ARENA_CHUNK as int)]@[i % (ARENA_CHUNK as int)])
    }
}

/// The chunks a run of pushes from length `l0` to `l1` opens: the multiples of `ARENA_CHUNK` in `[l0, l1)`.
pub open spec fn arena_opens(l0: nat, l1: nat) -> nat {
    ((l1 + ARENA_CHUNK - 1) / (ARENA_CHUNK as int) - (l0 + ARENA_CHUNK - 1) / (ARENA_CHUNK as int)) as nat
}

/// What pushing from length `l0` to `l1` costs: 3 a push, `1 + ARENA_CHUNK` a chunk opened, and the outer list's
/// allocation with its slots when the run starts empty.
pub open spec fn arena_cost(l0: nat, l1: nat) -> nat {
    (3 * (l1 - l0) + (1 + ARENA_CHUNK) * arena_opens(l0, l1) + if l0 == 0 && l1 > 0 {
        1 + ARENA_CHUNKS
    } else {
        0
    }) as nat
}

/// The constant part of a run's cost: one chunk opened and the outer list (`lemma_arena_cost`).
pub open spec fn c_arena_call() -> nat {
    (2 + ARENA_CHUNK + ARENA_CHUNKS) as nat
}

/// Dropping an arena: the outer list's free, its slots, and a free per chunk.
pub open spec fn c_arena_drop() -> nat {
    (1 + 2 * ARENA_CHUNKS) as nat
}

/// The most bytes an arena requests: the outer slots and every chunk.
pub open spec fn arena_bytes_max() -> nat {
    (ARENA_CHUNKS * ARENA_SLOT_BYTES + ARENA_CHUNKS * ARENA_CHUNK) as nat
}

/// Runs add: the cost from `l0` to `l2` is the cost to `l1` and on.
pub proof fn lemma_arena_cost_add(l0: nat, l1: nat, l2: nat)
    requires
        l0 <= l1 <= l2,
    ensures
        arena_cost(l0, l2) == arena_cost(l0, l1) + arena_cost(l1, l2),
{
    let c = ARENA_CHUNK as int;
    assert((l0 + c - 1) / c <= (l1 + c - 1) / c <= (l2 + c - 1) / c) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(l0 + c - 1, l1 + c - 1, c);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(l1 + c - 1, l2 + c - 1, c);
    }
    assert((1 + ARENA_CHUNK) * arena_opens(l0, l2) == (1 + ARENA_CHUNK) * arena_opens(l0, l1) + (1 + ARENA_CHUNK)
        * arena_opens(l1, l2)) by (nonlinear_arith)
        requires
            arena_opens(l0, l2) == arena_opens(l0, l1) + arena_opens(l1, l2),
    ;
}

/// A run of `k` pushes costs at most `5·k + c_arena_call()`: at most `k / ARENA_CHUNK + 1` chunks open in it.
pub proof fn lemma_arena_cost(l0: nat, l1: nat)
    requires
        l0 <= l1,
    ensures
        arena_cost(l0, l1) <= 5 * (l1 - l0) + c_arena_call(),
{
    let c = ARENA_CHUNK as int;
    let k = l1 - l0;
    let a = (l0 + c - 1) / c;
    let b = (l1 + c - 1) / c;
    assert(b <= a + k / c + 1) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l0 + c - 1, c);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l1 + c - 1, c);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(k, c);
        assert(c * b <= c * (a + k / c + 1) + c - 1) by (nonlinear_arith)
            requires
                l1 + c - 1 == c * b + (l1 + c - 1) % c,
                l0 + c - 1 == c * a + (l0 + c - 1) % c,
                k == c * (k / c) + k % c,
                0 <= (l1 + c - 1) % c < c,
                0 <= (l0 + c - 1) % c < c,
                0 <= k % c < c,
                l1 == l0 + k,
        ;
        assert(b <= a + k / c + 1) by (nonlinear_arith)
            requires
                c * b <= c * (a + k / c + 1) + c - 1,
                c == 1024,
        ;
    }
    vstd::arithmetic::div_mod::lemma_div_is_ordered(l0 + c - 1, l1 + c - 1, c);
    assert((1 + c) * (b - a) <= 2 * k + 1 + c) by (nonlinear_arith)
        requires
            0 <= b - a <= k / c + 1,
            c == 1024,
            k >= 0,
            c * (k / c) <= k,
    {
        assert((1 + c) * (b - a) <= (1 + c) * (k / c + 1)) by (nonlinear_arith)
            requires 0 <= b - a <= k / c + 1, c == 1024;
        assert((1 + c) * (k / c) <= 2 * k) by (nonlinear_arith)
            requires c * (k / c) <= k, c == 1024, k >= 0;
    }
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(k, c);
}

impl Arena {
    /// Chunk `j` is an exact `CapVec` of `ARENA_CHUNK` holding `min(ARENA_CHUNK, len − ARENA_CHUNK·j)` bytes.
    closed spec fn chunk_ok(&self, j: int) -> bool {
        let c = self.outer@[j];
        &&& c.wf()
        &&& c.cap() == ARENA_CHUNK
        &&& c@.len() == vstd::math::min(ARENA_CHUNK as int, self.len - ARENA_CHUNK * j)
    }

    /// `⌈len / ARENA_CHUNK⌉` chunks, every one full but the last; nothing allocated while empty.
    pub closed spec fn wf(&self) -> bool {
        &&& self.outer.wf()
        &&& self.len <= ARENA_MAX
        &&& self.outer.cap() == if self.len == 0 {
            0
        } else {
            ARENA_CHUNKS
        }
        &&& self.len == 0 ==> self.outer@.len() == 0
        &&& self.len > 0 ==> ARENA_CHUNK * (self.outer@.len() - 1) < self.len <= ARENA_CHUNK * self.outer@.len()
        &&& forall|j: int| 0 <= j < self.outer@.len() ==> #[trigger] self.chunk_ok(j)
    }

    /// The bytes requested: the outer slots once anything is stored, and the chunks.
    pub closed spec fn bytes(&self) -> nat {
        if self.len == 0 {
            0
        } else {
            (ARENA_CHUNKS * ARENA_SLOT_BYTES + self.outer@.len() * ARENA_CHUNK) as nat
        }
    }

    /// The allocations held: the outer list and its chunks.
    pub closed spec fn allocs(&self) -> nat {
        if self.len == 0 {
            0
        } else {
            1 + self.outer@.len()
        }
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self@.len() <= ARENA_MAX,
            self.bytes() <= arena_bytes_max(),
            // The chunks follow the bytes stored: less than a chunk is unused.
            self.bytes() <= ARENA_CHUNKS * ARENA_SLOT_BYTES + ARENA_CHUNK - 1 + self@.len(),
            self.allocs() <= 1 + ARENA_CHUNKS,
    {
        if self.len > 0 {
            self.outer.lemma_wf();
        }
    }

    /// The byte at `i` is in chunk `i / ARENA_CHUNK` at `i % ARENA_CHUNK`.
    proof fn lemma_at(&self, i: int)
        requires
            self.wf(),
            0 <= i < self.len,
        ensures
            0 <= i / (ARENA_CHUNK as int) < self.outer@.len(),
            0 <= i % (ARENA_CHUNK as int) < self.outer@[i / (ARENA_CHUNK as int)]@.len(),
            self.chunk_ok(i / (ARENA_CHUNK as int)),
            self@[i] == self.outer@[i / (ARENA_CHUNK as int)]@[i % (ARENA_CHUNK as int)],
    {
        let j = i / (ARENA_CHUNK as int);
        assert(self.chunk_ok(j));
    }

    /// No allocation.
    pub fn new() -> (r: Arena)
        ensures
            r.wf(),
            r@ == Seq::<u8>::empty(),
            r.bytes() == 0,
            r.allocs() == 0,
    {
        let r = Arena { outer: CapVec::new(0), len: 0 };
        assert(r@ =~= Seq::<u8>::empty());
        r
    }

    /// The length is a `usize`, so sums of positions within it do not overflow.
    pub proof fn lemma_len_fits(&self)
        ensures
            self@.len() <= usize::MAX,
    {
        assert(self@.len() == self.len as nat);
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.len
    }

    pub fn get(&self, i: usize) -> (r: u8)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r == self@[i as int],
    {
        proof {
            self.lemma_at(i as int);
        }
        *self.outer.index(i / ARENA_CHUNK).index(i % ARENA_CHUNK)
    }

    /// The bytes from `i` to the end of `i`'s chunk or to `end`, whichever comes first: a non-empty slice, O(1).
    pub fn piece(&self, i: usize, end: usize) -> (r: &[u8])
        requires
            self.wf(),
            i < end <= self@.len(),
        ensures
            1 <= r@.len(),
            i + r@.len() <= end,
            r@ == self@.subrange(i as int, i + r@.len()),
    {
        proof {
            self.lemma_at(i as int);
        }
        let j = i / ARENA_CHUNK;
        let o = i % ARENA_CHUNK;
        let c = self.outer.index(j);
        let s = c.as_slice();
        let stop = if end - i < c.len() - o {
            o + (end - i)
        } else {
            c.len()
        };
        let r = vstd::slice::slice_subrange(s, o, stop);
        proof {
            assert forall|m: int| 0 <= m < r@.len() implies r@[m] == self@.subrange(i as int, i + r@.len())[m] by {
                self.lemma_at(i + m);
                assert((i + m) / (ARENA_CHUNK as int) == j as int) by {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i as int, ARENA_CHUNK as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i + m, ARENA_CHUNK as int);
                    assert(0 <= o + m < ARENA_CHUNK);
                    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(j as int, o + m, ARENA_CHUNK as int);
                    assert(ARENA_CHUNK * j + o + m == i + m);
                }
                assert((i + m) % (ARENA_CHUNK as int) == o + m) by {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i + m, ARENA_CHUNK as int);
                }
            }
            assert(r@ =~= self@.subrange(i as int, i + r@.len()));
        }
        r
    }

    /// Appends `x` (cost `arena_cost(len, len + 1)`: the chunk out of `outer` and back and the write, or, at a chunk
    /// boundary, the new chunk's allocation and its slot writes, and at the first push `outer`'s).
    pub fn push_b(&mut self, x: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self)@.len() < ARENA_MAX,
            old(bud).n() >= arena_cost(old(self)@.len(), old(self)@.len() + 1),
        ensures
            forall|z: nat| z >= arena_z() ==> #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
            slot_bytes::<CapVec<u8>>() <= ARENA_SLOT_BYTES ==> final(bud).asked() + old(self).bytes() <= old(bud).asked()
                + final(self).bytes(),
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            old(bud).n() - final(bud).n() == arena_cost(old(self)@.len(), old(self)@.len() + 1),
    {
        let ghost o = self.outer@;
        let ghost l = self.len as int;
        proof {
            let c = ARENA_CHUNK as int;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l, c);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l + c - 1, c);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l + c, c);
            if l % c == 0 {
                assert((l + c) / c == (l + c - 1) / c + 1) by {
                    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(l / c + 1, 0, c);
                    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(l / c, c - 1, c);
                }
                assert(arena_opens(l as nat, (l + 1) as nat) == 1);
            } else {
                assert((l + c) / c == (l + c - 1) / c) by {
                    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(l / c + 1, l % c, c);
                    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(l / c + 1, l % c - 1, c);
                }
                assert(arena_opens(l as nat, (l + 1) as nat) == 0);
            }
        }
        if self.len % ARENA_CHUNK == 0 {
            if self.len == 0 {
                let ghost b0 = *bud;
                tick(Tracked(bud), (1 + ARENA_CHUNKS) as u64);
                self.outer = CapVec::new(ARENA_CHUNKS);
                proof {
                    Budget::ask_slots(bud, b0, ARENA_CHUNKS as nat, slot_bytes::<CapVec<u8>>());
                }
            }
            let ghost b1 = *bud;
            tick(Tracked(bud), (4 + ARENA_CHUNK) as u64);
            let mut c = CapVec::new(ARENA_CHUNK);
            proof {
                broadcast use vstd::layout::layout_of_primitives;
                Budget::ask_slots(bud, b1, ARENA_CHUNK as nat, slot_bytes::<u8>());
            }
            c.push(x);
            proof {
                assert(self.outer@.len() < ARENA_CHUNKS) by {
                    if l > 0 {
                        assert(ARENA_CHUNK * (o.len() - 1) < l);
                        assert(l == ARENA_CHUNK * o.len()) by (nonlinear_arith)
                            requires
                                ARENA_CHUNK * (o.len() - 1) < l <= ARENA_CHUNK * o.len(),
                                l % (ARENA_CHUNK as int) == 0,
                                l == ARENA_CHUNK * (l / (ARENA_CHUNK as int)),
                        ;
                    }
                }
            }
            self.outer.push(c);
            self.len = self.len + 1;
            proof {
                assert(self.outer@.len() == o.len() + 1);
                assert forall|j: int| 0 <= j < self.outer@.len() implies #[trigger] self.chunk_ok(j) by {
                    if j < o.len() {
                        assert(old(self).chunk_ok(j));
                        assert(self.outer@[j] == o[j]);
                    }
                }
                assert forall|i: int| 0 <= i < l + 1 implies #[trigger] self@[i] == old(self)@.push(x)[i] by {
                    if i < l {
                        old(self).lemma_at(i);
                    }
                }
                assert(self@ =~= old(self)@.push(x));
            }
        } else {
            tick(Tracked(bud), 3);
            let j = self.outer.len() - 1;
            proof {
                assert(old(self).chunk_ok(o.len() - 1));
            }
            let mut c = self.outer.replace(j, CapVec::new(0));
            c.push(x);
            let ghost c1 = c;
            let _ = self.outer.replace(j, c);
            self.len = self.len + 1;
            proof {
                assert(self.outer@ =~= o.update(o.len() - 1, c1));
                assert forall|j: int| 0 <= j < self.outer@.len() implies #[trigger] self.chunk_ok(j) by {
                    if j < o.len() - 1 {
                        assert(old(self).chunk_ok(j));
                    }
                }
                assert forall|i: int| 0 <= i < l + 1 implies #[trigger] self@[i] == old(self)@.push(x)[i] by {
                    if i < l {
                        old(self).lemma_at(i);
                    }
                }
                assert(self@ =~= old(self)@.push(x));
            }
        }
    }

    /// Appends `s` byte by byte (cost `arena_cost(len, len + s.len())`).
    pub fn push_slice_b(&mut self, s: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self)@.len() + s@.len() <= ARENA_MAX,
            old(bud).n() >= arena_cost(old(self)@.len(), old(self)@.len() + s@.len()),
        ensures
            forall|z: nat| z >= arena_z() ==> #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
            slot_bytes::<CapVec<u8>>() <= ARENA_SLOT_BYTES ==> final(bud).asked() + old(self).bytes() <= old(bud).asked()
                + final(self).bytes(),
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            old(bud).n() - final(bud).n() == arena_cost(old(self)@.len(), old(self)@.len() + s@.len()),
    {
        let ghost b0 = bud.n();
        let ghost l0 = self@.len();
        let mut i: usize = 0;
        while i < s.len()
            invariant
                forall|z: nat| z >= arena_z() ==> #[trigger] owed(*bud, z) <= owed(*old(bud), z),
                slot_bytes::<CapVec<u8>>() <= ARENA_SLOT_BYTES ==> bud.asked() + old(self).bytes() <= old(bud).asked() + self.bytes(),
                self.wf(),
                i <= s@.len(),
                l0 == old(self)@.len(),
                l0 + s@.len() <= ARENA_MAX,
                self@ == old(self)@ + s@.subrange(0, i as int),
                b0 == old(bud).n(),
                b0 >= arena_cost(l0, l0 + s@.len()),
                b0 - bud.n() == arena_cost(l0, (l0 + i) as nat),
            decreases bud.n(),
        {
            proof {
                lemma_arena_cost_add(l0, (l0 + i) as nat, (l0 + i + 1) as nat);
                lemma_arena_cost_add(l0, (l0 + i + 1) as nat, l0 + s@.len());
            }
            self.push_b(s[i], Tracked(bud));
            proof {
                assert(old(self)@ + s@.subrange(0, i + 1) =~= (old(self)@ + s@.subrange(0, i as int)).push(
                    s@[i as int],
                ));
            }
            i = i + 1;
        }
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
}

} // verus!

const _: () = assert!(core::mem::size_of::<crate::capvec::Slot<CapVec<u8>>>() <= ARENA_SLOT_BYTES);
