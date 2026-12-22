//! Translation validation (docs/x86/design.md §8): an untrusted producer proposes, per function, points where the MIR and
//! the machine code meet and what relates them there; the checker accepts only if every path between two points keeps the
//! relation, and one proof turns accepted certificates into `refine::fn_refines` or `eff::eff_refines`. Calls are checked against the table:
//! row `k`'s check may use the other rows' refinement and `mem`'s contracts for the calls it makes, and the soundness proof is one induction on
//! MIR fuel over the whole table.
use crate::abi::World;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::mem::mem_ok;
use crate::mem::{check_mem, MemTab};
use crate::isa::{Gpr, Width};
#[cfg(verus_keep_ghost)]
use crate::eff::{eff_refines, eff_sat};
#[cfg(verus_keep_ghost)]
use crate::refine::*;
use crate::refine::Row;
use ctmir::mir::{MirCrate, Place};
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::pipeline::ct_mir;
use vstd::prelude::*;

verus! {

/// Where a MIR scalar lives: a register, XMM bytes from `lane`, the frame at `rsp0 + disp`, argument `arg`'s pointee at
/// `off`, or the image at `off`.
pub enum XLoc { Gpr(Gpr), Xmm { x: u8, lane: u8 }, Stack { disp: i64 }, Arg { arg: u32, off: u64 }, Image { off: u64 } }

/// The scalar at `place` of call depth `depth` equals the `w` bytes at `at`.
pub struct Atom { pub depth: u32, pub place: Place, pub at: XLoc, pub w: Width }

/// A meeting point: the MIR call stack as `(instance, block)` pairs, outermost first (more than one where LLVM inlined),
/// the image offset of the next instruction, and the relation.
pub struct Cut { pub stack: Vec<(usize, usize)>, pub pc: u64, pub rel: Vec<Atom> }

pub struct Cert { pub cuts: Vec<Cut> }

/// The leakage function row `k`'s certificate determines, `None` where it claims behaviour only. The callees' come from
/// their certificates in `cs`. At each cut it holds the whole trace up to there, so that `leak_mono` loses no order.
// SC-STUB: cl-x86-tv
pub open spec fn leak_of(w: World, tab: Seq<Row>, k: nat, cs: Seq<Cert>) -> Option<LeakFn> {
    None
}

/// The per-function judgement on row `k`, given the certificates of the rows it calls.
// SC-STUB: cl-x86-tv
pub open spec fn cert_ok(w: World, tab: Seq<Row>, k: nat, cs: Seq<Cert>) -> bool {
    false
}

// SC-STUB: cl-x86-tv
pub fn check_cert(img: &Image, mt: &MemTab, m: &MirCrate, pol: &Policy, tab: &Vec<Row>, k: usize, cs: &Vec<Cert>) -> (r: bool)
    requires k < tab@.len() == cs@.len(),
    ensures r ==> cert_ok(World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, tab@, k as nat, cs@),
{
    false
}

/// The claim of row `r`'s kind, and that it is not vacuous.
pub open spec fn row_ok(w: World, r: Row, f: Option<LeakFn>) -> bool {
    if r.eff { eff_refines(w, r) && eff_sat(w, r) } else { fn_refines(w, r, f) && entry_sat(w, r) }
}

/// A table whose every row is accepted refines, if the byte routines keep their contracts, and each row's hypotheses can be met.
// SC-STUB: cl-x86-tv
pub proof fn lemma_table_sound(w: World, tab: Seq<Row>, cs: Seq<Cert>, k: int)
    requires
        mem_ok(w.img, w.mem),
        tab.len() == cs.len(),
        forall|j: int| 0 <= j < tab.len() ==> #[trigger] cert_ok(w, tab, j as nat, cs),
        0 <= k < tab.len(),
    ensures
        row_ok(w, tab[k], leak_of(w, tab, k as nat, cs)),
{
    assert(cert_ok(w, tab, k as nat, cs));
}

/// Row `r` as the report states it: `row_ok`, and with a `LeakFn` MIR constant time under `lab` carried over.
pub open spec fn row_sound(w: World, r: Row, f: Option<LeakFn>, lab: Seq<bool>) -> bool {
    row_ok(w, r, f) && (!r.eff && f is Some && ct_mir(w.m, w.cp, r.inst as nat, lab) ==> ct_x86(w, r, f->Some_0, lab))
}

/// Checks a whole table. The labels are ghost: `ct_mir` for them is `ctmir::pipeline`'s result on the same dump.
pub fn check_table(img: &Image, mt: &MemTab, m: &MirCrate, pol: &Policy, tab: &Vec<Row>, cs: &Vec<Cert>, Ghost(labs): Ghost<Seq<Seq<bool>>>) -> (r: bool)
    ensures
        r ==> tab@.len() == cs@.len() && forall|k: int| 0 <= k < tab@.len() ==>
            #[trigger] row_sound(World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, tab@[k],
                leak_of(World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, tab@, k as nat, cs@), labs[k]),
{
    let ghost w = World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) };
    if tab.len() != cs.len() || !check_mem(img, mt) {
        return false;
    }
    let mut k: usize = 0;
    while k < tab.len()
        invariant
            mem_ok(w.img, w.mem),
            k <= tab@.len() == cs@.len(),
            w == (World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }),
            forall|j: int| 0 <= j < k ==> #[trigger] cert_ok(w, tab@, j as nat, cs@),
        decreases tab@.len() - k,
    {
        if !check_cert(img, mt, m, pol, tab, k, cs) {
            return false;
        }
        k += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < tab@.len() implies #[trigger] row_sound(w, tab@[k], leak_of(w, tab@, k as nat, cs@), labs[k]) by {
            let i = tab@[k].inst as nat;
            let f = leak_of(w, tab@, k as nat, cs@);
            lemma_table_sound(w, tab@, cs@, k);
            if !tab@[k].eff && f is Some && ct_mir(w.m, w.cp, i, labs[k]) {
                theorem_carry_ct(w, tab@[k], f->Some_0, labs[k]);
            }
        }
    }
    true
}

} // verus!
