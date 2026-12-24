//! **`__rust_alloc` and `__rust_dealloc` in the image** (docs/x86/runtime.md §6, calls.md E7): each puts the records' address before its arguments and
//! goes to `rt_alloc` or `rt_free` in its own place, so the routine returns to the caller.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::alloc::req_ok;
use crate::alloc::AllocFn;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{heap_ok, own, view};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{heap_call, lemma_heap_call};
#[cfg(verus_keep_ghost)]
use crate::ef_realloc::aside;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::lemma_own_same;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::loose;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_img::img_ok;
use crate::mem_img::img_ok_x;
use crate::mem_run::Fix;
use crate::rt_mid::*;
use crate::rt_re::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::segs_apart;
#[cfg(verus_keep_ghost)]
use heap::model::*;
use vstd::prelude::*;

verus! {

/// `rt_alloc`'s arguments: the records, the size, the alignment.
pub open spec fn al_go(t: ReTab) -> WantV {
    WantV {
        ret: false,
        pc: t.alloc,
        regs: seq![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (3, Ex::V(7)), (4, Ex::S(0)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: seq![],
    }
}

/// `rt_free`'s: the records, the block, the size, the alignment.
pub open spec fn de_go(t: ReTab) -> WantV {
    WantV {
        ret: false,
        pc: t.free,
        regs: seq![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (1, Ex::V(6)), (3, Ex::V(7)), (4, Ex::S(0)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: seq![],
    }
}

/// **`__rust_alloc`'s code at `sym`.**
pub open spec fn al_row(img: Image, t: ReTab, sym: u64) -> bool { tab_ok(img, t) && leap(img, 0, sym, 0, seq![], seq![(Rax::Any, al_go(t))]) }

/// **`__rust_dealloc`'s code at `sym`.**
pub open spec fn de_row(img: Image, t: ReTab, sym: u64) -> bool { tab_ok(img, t) && leap(img, 0, sym, 0, seq![], seq![(Rax::Any, de_go(t))]) }

/// A block is given back at `sym`: by `__rust_dealloc`, or, if `d`, by `rt_free` itself, where `__rust_dealloc` was inlined and the file
/// is for fixed addresses, so that the address of the records is a number.
pub open spec fn fr_row(img: Image, t: ReTab, sym: u64, d: bool) -> bool { if d { tab_ok(img, t) && img.fixed && sym == t.free } else { de_row(img, t, sym) } }

/// The block, its size and its alignment: `rt_free` has the records before them.
pub open spec fn fr_p(d: bool, s: MState) -> u64 { if d { s.gpr[6] } else { s.gpr[7] } }

pub open spec fn fr_n(d: bool, s: MState) -> u64 { if d { s.gpr[2] } else { s.gpr[6] } }

pub open spec fn fr_a(d: bool, s: MState) -> u64 { if d { s.gpr[1] } else { s.gpr[2] } }

/// The registers a function gives back are as in `s`.
pub open spec fn as_saved(s: MState, u: MState) -> bool { u.gpr[3] == s.gpr[3] && u.gpr[5] == s.gpr[5] && forall|j: int| 12 <= j < 16 ==> #[trigger] u.gpr[j] == s.gpr[j] }

proof fn v_al(img: Image, lay: Layout, t: MState, u: MState, tab: ReTab)
    requires came_to(img, lay, 0, t, seq![], u, al_go(tab)), state_ok(t),
    ensures u.gpr[7] == wrap(lay.base + tab.recs), u.gpr[6] == t.gpr[7], u.gpr[2] == t.gpr[6], u.gpr[4] == lay.rsp, as_saved(t, u), u.rip == wrap(lay.base + tab.alloc),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, seq![]);
    let w = al_go(tab);
    assert(w.regs[0].0 == 7);
    assert(w.regs[1].0 == 6);
    assert(w.regs[2].0 == 2);
    assert(w.regs[3].0 == 3);
    assert(w.regs[4].0 == 4);
    assert(w.regs[5].0 == 5);
    assert(w.regs[6].0 == 12);
    assert(w.regs[7].0 == 13);
    assert(w.regs[8].0 == 14);
    assert(w.regs[9].0 == 15);
}

proof fn v_de(img: Image, lay: Layout, t: MState, u: MState, tab: ReTab)
    requires came_to(img, lay, 0, t, seq![], u, de_go(tab)), state_ok(t),
    ensures
        u.gpr[7] == wrap(lay.base + tab.recs), u.gpr[6] == t.gpr[7], u.gpr[2] == t.gpr[6], u.gpr[1] == t.gpr[2], u.gpr[4] == lay.rsp, as_saved(t, u), u.rip == wrap(lay.base + tab.free),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, seq![]);
    let w = de_go(tab);
    assert(w.regs[0].0 == 7);
    assert(w.regs[1].0 == 6);
    assert(w.regs[2].0 == 2);
    assert(w.regs[3].0 == 1);
    assert(w.regs[4].0 == 3);
    assert(w.regs[5].0 == 4);
    assert(w.regs[6].0 == 5);
    assert(w.regs[7].0 == 12);
    assert(w.regs[8].0 == 13);
    assert(w.regs[9].0 == 14);
    assert(w.regs[10].0 == 15);
}

/// A frame of no bytes: the memory is the same, so the heap is, and what the routine does from `u` it does from `s`.
proof fn lemma_from(s: MState, u: MState, t: MState, hp: u64, r: u64, q: Req)
    requires aside(s, u, frame(r, 0)), heap_ok(s, hp),
    ensures heap_ok(u, hp), view(u, hp) == view(s, hp), forall|x: int| #[trigger] loose(u, hp, x) == loose(s, hp, x), heap_call(u, t, hp, q) ==> heap_call(s, t, hp, q),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    assert forall|a: u64| #[trigger] own(s, hp, a as int) implies u.mem[a] == s.mem[a] by { crate::ef_wrote::lemma_own_there(s, hp, a); }
    lemma_own_same(s, u, hp);
}

proof fn lemma_back(lay: Layout, s: MState, u: MState, t: MState)
    requires as_saved(s, u), crate::abi::sysv_ret(u, t), u.gpr[4] == lay.rsp, le_bytes(u.mem, lay.rsp, 8) == lay.ret,
    ensures restored(lay, s, t),
{
}

/// **`__rust_alloc`**: from its entry with a size that is not 0, the request is served and the code returns.
#[verifier::spinoff_prover]
pub proof fn thm_al(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, hp: u64) -> (t: MState)
    requires al_row(img, tab, sym), enters_at(img, z, lay, 0, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 0), s.gpr[7] >= 1, s.gpr[6] >= 1,
    ensures ({
        let q = Req::Alloc { size: s.gpr[7], align: s.gpr[6] };
        restored(lay, s, t) && state_ok(t) && reaches(z, s, t) && heap_call(s, t, hp, q) && t.gpr[0] == step(view(s, hp), q).1
    }),
{
    hide(heap_ok);
    hide(view);
    hide(loose);
    hide(step);
    hide(loaded);
    hide(came_to);
    hide(al_go);
    hide(heap_call);
    hide(tab_ok);
    let q = Req::Alloc { size: s.gpr[7], align: s.gpr[6] };
    let ws = seq![(Rax::Any, al_go(tab))];
    let (j, u) = lemma_take(img, z, lay, 0, s, sym, 0, seq![], seq![], ws);
    assert(ws[j].1 == al_go(tab));
    v_al(img, lay, s, u, tab);
    let t = lemma_asked(img, tab, z, lay, 0, s, u, hp, s.gpr[7], s.gpr[6]);
    lemma_from(s, u, t, hp, lay.rsp, q);
    lemma_back(lay, s, u, t);
    lemma_reaches(z, s, u, t);
    t
}

/// **`rt_free`** itself, from its entry.
#[verifier::spinoff_prover]
proof fn thm_fr(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, hp: u64) -> (t: MState)
    requires
        fr_row(img, tab, sym, true), enters_at(img, z, lay, 0, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 0), s.gpr[7] == hp,
        req_ok(view(s, hp), Req::Free { ptr: s.gpr[6], size: s.gpr[2], align: s.gpr[1] }),
    ensures
        restored(lay, s, t) && state_ok(t) && reaches(z, s, t) && heap_call(s, t, hp, Req::Free { ptr: s.gpr[6], size: s.gpr[2], align: s.gpr[1] }),
{
    hide(heap_ok);
    hide(view);
    hide(loose);
    hide(step);
    hide(req_ok);
    hide(loaded);
    hide(heap_call);
    hide(tab_ok);
    let t = lemma_heap(img, tab, z, lay, 0, s, hp, AllocFn::Free);
    lemma_heap_call(AllocFn::Free, s, t);
    lemma_back(lay, s, s, t);
    t
}

/// **A block given back**, either way.
pub proof fn thm_de(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, hp: u64, d: bool) -> (t: MState)
    requires
        fr_row(img, tab, sym, d), enters_at(img, z, lay, 0, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 0), d ==> s.gpr[7] == hp,
        req_ok(view(s, hp), Req::Free { ptr: fr_p(d, s), size: fr_n(d, s), align: fr_a(d, s) }),
    ensures
        restored(lay, s, t) && state_ok(t) && reaches(z, s, t) && heap_call(s, t, hp, Req::Free { ptr: fr_p(d, s), size: fr_n(d, s), align: fr_a(d, s) }),
{
    if d { thm_fr(img, tab, z, lay, s, sym, hp) } else { thm_de_leap(img, tab, z, lay, s, sym, hp) }
}

/// **`__rust_dealloc`**: from its entry with a live block, the block is given back and the code returns.
#[verifier::spinoff_prover]
proof fn thm_de_leap(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, hp: u64) -> (t: MState)
    requires
        de_row(img, tab, sym), enters_at(img, z, lay, 0, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 0),
        req_ok(view(s, hp), Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }),
    ensures
        restored(lay, s, t) && state_ok(t) && reaches(z, s, t) && heap_call(s, t, hp, Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }),
{
    hide(heap_ok);
    hide(view);
    hide(loose);
    hide(step);
    hide(req_ok);
    hide(loaded);
    hide(came_to);
    hide(de_go);
    hide(heap_call);
    hide(tab_ok);
    let q = Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] };
    let ws = seq![(Rax::Any, de_go(tab))];
    let (j, u) = lemma_take(img, z, lay, 0, s, sym, 0, seq![], seq![], ws);
    assert(ws[j].1 == de_go(tab));
    v_de(img, lay, s, u, tab);
    lemma_from(s, u, u, hp, lay.rsp, q);
    let t = lemma_heap(img, tab, z, lay, 0, u, hp, AllocFn::Free);
    lemma_heap_call(AllocFn::Free, u, t);
    lemma_from(s, u, t, hp, lay.rsp, q);
    lemma_back(lay, s, u, t);
    lemma_reaches(z, s, u, t);
    t
}

// ---- the check ----

/// `__rust_alloc` is at `sym`.
pub fn check_alloc(img: &Image, t: &ReTab, sym: u64) -> (r: bool)
    ensures r ==> al_row(*img, *t, sym),
{
    hide(img_ok);
    hide(tab_ok);
    if !img_ok_x(img) || !tab_ok_x(img, t) { return false; }
    proof { assert(segs_apart(*img)) by { reveal(img_ok); } }
    let stops: Vec<u64> = vec![t.alloc, t.free, t.cpy, t.set];
    let w = vec![(Rax::Any, Want { ret: false, pc: t.alloc, regs: vec![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (3, Ex::V(7)), (4, Ex::S(0)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: Vec::new() })];
    let offs: Vec<u64> = Vec::new();
    proof { assert(w@[0].1@ =~= al_go(*t)); assert(wants_v(w@) =~= seq![(Rax::Any, al_go(*t))]); assert(offs@ =~= seq![]); }
    check_leap(img, 0, sym, 0, &offs, &stops, &w)
}

/// `__rust_dealloc` is at `sym`.
pub fn check_dealloc(img: &Image, t: &ReTab, sym: u64) -> (r: bool)
    ensures r ==> de_row(*img, *t, sym),
{
    hide(img_ok);
    hide(tab_ok);
    if !img_ok_x(img) || !tab_ok_x(img, t) { return false; }
    proof { assert(segs_apart(*img)) by { reveal(img_ok); } }
    let stops: Vec<u64> = vec![t.alloc, t.free, t.cpy, t.set];
    let w = vec![(Rax::Any, Want { ret: false, pc: t.free, regs: vec![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (1, Ex::V(6)), (3, Ex::V(7)), (4, Ex::S(0)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: Vec::new() })];
    let offs: Vec<u64> = Vec::new();
    proof { assert(w@[0].1@ =~= de_go(*t)); assert(wants_v(w@) =~= seq![(Rax::Any, de_go(*t))]); assert(offs@ =~= seq![]); }
    check_leap(img, 0, sym, 0, &offs, &stops, &w)
}

/// `rt_free` is at `sym`.
pub fn check_free(img: &Image, t: &ReTab, sym: u64) -> (r: bool)
    ensures r ==> fr_row(*img, *t, sym, true),
{
    img.fixed && sym == t.free && tab_ok_x(img, t)
}

} // verus!
