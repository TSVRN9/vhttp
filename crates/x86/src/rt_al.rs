//! **`__rust_alloc` and `__rust_dealloc` in the image** (docs/x86/runtime.md §6, calls.md E7): each puts the records' address before its arguments, calls `rt_alloc` or `rt_free` with a word pushed to
//! keep the stack even, and returns.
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

/// The call of `rt_alloc`, which returns to `back`: the records, the size, the alignment.
pub open spec fn al_go(t: ReTab, back: u64) -> WantV {
    WantV {
        ret: false,
        pc: t.alloc,
        regs: seq![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (3, Ex::V(7)), (4, Ex::S(16)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: seq![(8u64, Ex::V(4)), (16, Ex::A(back))],
    }
}

/// That of `rt_free`: the records, the block, the size, the alignment.
pub open spec fn de_go(t: ReTab, back: u64) -> WantV {
    WantV {
        ret: false,
        pc: t.free,
        regs: seq![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (1, Ex::V(6)), (3, Ex::V(7)), (4, Ex::S(16)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: seq![(8u64, Ex::V(4)), (16, Ex::A(back))],
    }
}

/// The return, with rax as `k` says: a variable of the entry, or the word that was pushed.
pub open spec fn go_back(k: usize) -> WantV {
    WantV {
        ret: true,
        pc: 0,
        regs: seq![(0usize, Ex::V(k)), (3, Ex::V(7)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: seq![],
    }
}

/// From the entry `sym` to the call `go`, and from where it returns, `b`, back.
pub open spec fn stub(img: Image, sym: u64, go: WantV, b: u64, k: usize) -> bool { leap(img, 16, sym, 0, seq![], seq![(Rax::Any, go)]) && leap(img, 16, b, 8, seq![8], seq![(Rax::Any, go_back(k))]) }

/// **`__rust_alloc`'s code at `sym`.**
pub open spec fn al_row(img: Image, t: ReTab, sym: u64) -> bool { tab_ok(img, t) && exists|b: u64| #[trigger] stub(img, sym, al_go(t, b), b, 4) }

/// **`__rust_dealloc`'s code at `sym`.**
pub open spec fn de_row(img: Image, t: ReTab, sym: u64) -> bool { tab_ok(img, t) && exists|b: u64| #[trigger] stub(img, sym, de_go(t, b), b, 28) }

/// A block is given back at `sym`: by `__rust_dealloc`, or, if `d`, by `rt_free` itself, where `__rust_dealloc` was inlined and the file
/// is for fixed addresses, so that the address of the records is a number.
pub open spec fn fr_row(img: Image, t: ReTab, sym: u64, d: bool) -> bool { if d { tab_ok(img, t) && img.fixed && sym == t.free } else { de_row(img, t, sym) } }

/// The block, its size and its alignment: `rt_free` has the records before them.
pub open spec fn fr_p(d: bool, s: MState) -> u64 { if d { s.gpr[6] } else { s.gpr[7] } }

pub open spec fn fr_n(d: bool, s: MState) -> u64 { if d { s.gpr[2] } else { s.gpr[6] } }

pub open spec fn fr_a(d: bool, s: MState) -> u64 { if d { s.gpr[1] } else { s.gpr[2] } }

/// The registers a function gives back are as in `s`.
pub open spec fn as_saved(s: MState, u: MState) -> bool { u.gpr[3] == s.gpr[3] && u.gpr[5] == s.gpr[5] && forall|j: int| 12 <= j < 16 ==> #[trigger] u.gpr[j] == s.gpr[j] }

proof fn v_al(img: Image, lay: Layout, t: MState, u: MState, tab: ReTab, back: u64)
    requires came_to(img, lay, 16, t, seq![], u, al_go(tab, back)), state_ok(t), lay.rsp >= 16,
    ensures
        u.gpr[7] == wrap(lay.base + tab.recs), u.gpr[6] == t.gpr[7], u.gpr[2] == t.gpr[6], u.gpr[4] == lay.rsp - 16, as_saved(t, u), u.rip == wrap(lay.base + tab.alloc),
        le_bytes(u.mem, (lay.rsp - 8) as u64, 8) == t.gpr[0], le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + back),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, seq![]);
    let w = al_go(tab, back);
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
    assert(w.words[0].0 == 8);
    assert(w.words[1].0 == 16);
}

proof fn v_de(img: Image, lay: Layout, t: MState, u: MState, tab: ReTab, back: u64)
    requires came_to(img, lay, 16, t, seq![], u, de_go(tab, back)), state_ok(t), lay.rsp >= 16,
    ensures
        u.gpr[7] == wrap(lay.base + tab.recs), u.gpr[6] == t.gpr[7], u.gpr[2] == t.gpr[6], u.gpr[1] == t.gpr[2], u.gpr[4] == lay.rsp - 16, as_saved(t, u), u.rip == wrap(lay.base + tab.free),
        le_bytes(u.mem, (lay.rsp - 8) as u64, 8) == t.gpr[0], le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + back),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, seq![]);
    let w = de_go(tab, back);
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
    assert(w.words[0].0 == 8);
    assert(w.words[1].0 == 16);
}

/// The return, from the state `t` in which the call came back.
proof fn v_back(img: Image, lay: Layout, t: MState, vals: Seq<u64>, u: MState, s: MState, k: usize)
    requires came_to(img, lay, 16, t, vals, u, go_back(k)), k == 4 || k == 28, state_ok(t), vals.len() == 1, as_saved(s, t), lay.rsp >= 16,
    ensures restored(lay, s, u), k == 4 ==> u.gpr[0] == t.gpr[0],
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, vals);
    let w = go_back(k);
    assert(w.regs[0].0 == 0);
    assert(w.regs[1].0 == 3);
    assert(w.regs[2].0 == 5);
    assert(w.regs[3].0 == 12);
    assert(w.regs[4].0 == 13);
    assert(w.regs[5].0 == 14);
    assert(w.regs[6].0 == 15);
}

/// From the return of the call, `t`, back to the caller. `s` is the entry, `u` the call.
#[verifier::spinoff_prover]
proof fn lemma_out(img: Image, z: Fix, lay: Layout, s: MState, u: MState, t: MState, go: WantV, sym: u64, b: u64, k: usize) -> (g: MState)
    requires
        stub(img, sym, go, b, k), k == 4 || k == 28, sits(img, z, lay, 16, u), off_frame(u, t, lay.rsp, 16), crate::abi::sysv_ret(u, t), state_ok(t), u.gpr[4] == lay.rsp - 16, as_saved(s, u),
        le_bytes(u.mem, (lay.rsp - 8) as u64, 8) == s.gpr[0], le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + b),
    ensures restored(lay, s, g), k == 4 ==> g.gpr[0] == t.gpr[0], state_ok(g), aside(t, g, frame(lay.rsp, 16)), reaches(z, t, g),
{
    hide(loaded);
    hide(le_bytes);
    hide(came_to);
    hide(go_back);
    let vals = seq![s.gpr[0]];
    lemma_starts(img, z, lay, 16, u, t, b, seq![8], vals);
    let ws = seq![(Rax::Any, go_back(k))];
    let (j, g) = lemma_take(img, z, lay, 16, t, b, 8, seq![8], vals, ws);
    assert(ws[j].1 == go_back(k));
    assert(as_saved(s, t)) by { assert forall|j: int| 12 <= j < 16 implies #[trigger] t.gpr[j] == s.gpr[j] by { assert(u.gpr[j] == s.gpr[j]); } }
    v_back(img, lay, t, vals, g, s, k);
    g
}

/// The states a call goes through: at `rt_alloc` or `rt_free`, back from it, and back at the caller.
pub ghost struct Thru { pub u: MState, pub t: MState, pub g: MState }

/// Between the entry `s` and the return the request `q` was served, and besides it only the frame was written.
pub open spec fn thru(z: Fix, lay: Layout, s: MState, r: Thru, hp: u64, q: Req) -> bool {
    let d = frame(lay.rsp, 16);
    restored(lay, s, r.g) && state_ok(r.g) && reaches(z, s, r.g) && aside(s, r.u, d) && heap_call(r.u, r.t, hp, q) && aside(r.t, r.g, d)
}

proof fn lemma_back(lay: Layout, s: MState, u: MState, t: MState)
    requires as_saved(s, u), crate::abi::sysv_ret(u, t), u.gpr[4] == lay.rsp, le_bytes(u.mem, lay.rsp, 8) == lay.ret,
    ensures restored(lay, s, t),
{
}

/// **`__rust_alloc`**: from its entry with a size that is not 0, the request is served and the code returns.
#[verifier::spinoff_prover]
pub proof fn thm_al(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, hp: u64) -> (r: Thru)
    requires al_row(img, tab, sym), enters_at(img, z, lay, 16, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 16), s.gpr[7] >= 1, s.gpr[6] >= 1,
    ensures ({
        let q = Req::Alloc { size: s.gpr[7], align: s.gpr[6] };
        thru(z, lay, s, r, hp, q) && r.g.gpr[0] == step(view(s, hp), q).1
    }),
{
    hide(heap_ok);
    hide(view);
    hide(loose);
    hide(step);
    hide(loaded);
    hide(came_to);
    hide(al_go);
    hide(go_back);
    hide(heap_call);
    hide(tab_ok);
    let b = choose|b: u64| #[trigger] stub(img, sym, al_go(tab, b), b, 4);
    let ws = seq![(Rax::Any, al_go(tab, b))];
    let (j, u) = lemma_take(img, z, lay, 16, s, sym, 0, seq![], seq![], ws);
    assert(ws[j].1 == al_go(tab, b));
    v_al(img, lay, s, u, tab, b);
    let t = lemma_asked(img, tab, z, lay, 16, s, u, hp, s.gpr[7], s.gpr[6]);
    let g = lemma_out(img, z, lay, s, u, t, al_go(tab, b), sym, b, 4);
    lemma_reaches(z, s, u, t);
    lemma_reaches(z, s, t, g);
    Thru { u, t, g }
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

/// A function that may use 16 bytes of stack need not.
proof fn lemma_no_frame(img: Image, z: Fix, lay: Layout, s: MState, sym: u64, hp: u64)
    requires enters_at(img, z, lay, 16, s, sym), calm(s, hp, lay.rsp, 16),
    ensures enters_at(img, z, lay, 0, s, sym), calm(s, hp, lay.rsp, 0),
{
    hide(loaded);
    hide(heap_ok);
    hide(loose);
}

/// **A block given back**, either way.
pub proof fn thm_de(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, hp: u64, d: bool) -> (r: Thru)
    requires
        fr_row(img, tab, sym, d), enters_at(img, z, lay, 16, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 16), d ==> s.gpr[7] == hp,
        req_ok(view(s, hp), Req::Free { ptr: fr_p(d, s), size: fr_n(d, s), align: fr_a(d, s) }),
    ensures thru(z, lay, s, r, hp, Req::Free { ptr: fr_p(d, s), size: fr_n(d, s), align: fr_a(d, s) }),
{
    if d {
        lemma_no_frame(img, z, lay, s, sym, hp);
        let t = thm_fr(img, tab, z, lay, s, sym, hp);
        Thru { u: s, t, g: t }
    } else { thm_de_leap(img, tab, z, lay, s, sym, hp) }
}

/// **`__rust_dealloc`**: from its entry with a live block, the block is given back and the code returns.
#[verifier::spinoff_prover]
proof fn thm_de_leap(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, hp: u64) -> (r: Thru)
    requires
        de_row(img, tab, sym), enters_at(img, z, lay, 16, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 16),
        req_ok(view(s, hp), Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }),
    ensures thru(z, lay, s, r, hp, Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }),
{
    hide(heap_ok);
    hide(view);
    hide(loose);
    hide(step);
    hide(req_ok);
    hide(loaded);
    hide(came_to);
    hide(de_go);
    hide(go_back);
    hide(heap_call);
    hide(tab_ok);
    let b = choose|b: u64| #[trigger] stub(img, sym, de_go(tab, b), b, 28);
    let ws = seq![(Rax::Any, de_go(tab, b))];
    let (j, u) = lemma_take(img, z, lay, 16, s, sym, 0, seq![], seq![], ws);
    assert(ws[j].1 == de_go(tab, b));
    v_de(img, lay, s, u, tab, b);
    lemma_calm(s, u, hp, lay.rsp, 16, 0, 0);
    let t = lemma_heap(img, tab, z, lay, 16, u, hp, AllocFn::Free);
    lemma_heap_call(AllocFn::Free, u, t);
    let g = lemma_out(img, z, lay, s, u, t, de_go(tab, b), sym, b, 28);
    lemma_reaches(z, s, u, t);
    lemma_reaches(z, s, t, g);
    Thru { u, t, g }
}

// ---- the check ----

/// From `sym` the code makes the call `w`, and from where that returns, `b`, it goes back.
fn stub_x(img: &Image, stops: &Vec<u64>, sym: u64, w: Want, b: u64, k: usize) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> stub(*img, sym, w@, b, k),
{
    let ghost go = w@;
    let w = vec![(Rax::Any, w)];
    let (none, offs): (Vec<u64>, Vec<u64>) = (Vec::new(), vec![8]);
    let v = vec![(Rax::Any, Want { ret: true, pc: 0, regs: vec![(0usize, Ex::V(k)), (3, Ex::V(7)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: Vec::new() })];
    proof {
        assert(wants_v(w@) =~= seq![(Rax::Any, go)]);
        assert(v@[0].1@ =~= go_back(k));
        assert(wants_v(v@) =~= seq![(Rax::Any, go_back(k))]);
        assert(none@ =~= seq![]);
        assert(offs@ =~= seq![8]);
    }
    check_leap(img, 16, sym, 0, &none, stops, &w) && check_leap(img, 16, b, 8, &offs, stops, &v)
}

/// `__rust_alloc` is at `sym`.
pub fn check_alloc(img: &Image, t: &ReTab, sym: u64) -> (r: bool)
    ensures r ==> al_row(*img, *t, sym),
{
    hide(img_ok);
    hide(tab_ok);
    if !img_ok_x(img) || !tab_ok_x(img, t) { return false; }
    proof { assert(segs_apart(*img)) by { reveal(img_ok); } }
    let stops: Vec<u64> = vec![t.alloc, t.free, t.cpy, t.set];
    let none: Vec<u64> = Vec::new();
    let b = match back_of(img, 16, sym, 0, &none, &stops) { Some(b) => b, None => return false };
    let w = Want { ret: false, pc: t.alloc, regs: vec![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (3, Ex::V(7)), (4, Ex::S(16)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: vec![(8u64, Ex::V(4)), (16, Ex::A(b))] };
    proof { assert(w@ =~= al_go(*t, b)); }
    stub_x(img, &stops, sym, w, b, 4)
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
    let none: Vec<u64> = Vec::new();
    let b = match back_of(img, 16, sym, 0, &none, &stops) { Some(b) => b, None => return false };
    let w = Want { ret: false, pc: t.free, regs: vec![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (1, Ex::V(6)), (3, Ex::V(7)), (4, Ex::S(16)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: vec![(8u64, Ex::V(4)), (16, Ex::A(b))] };
    proof { assert(w@ =~= de_go(*t, b)); }
    stub_x(img, &stops, sym, w, b, 28)
}

/// `rt_free` is at `sym`.
pub fn check_free(img: &Image, t: &ReTab, sym: u64) -> (r: bool)
    ensures r ==> fr_row(*img, *t, sym, true),
{
    img.fixed && sym == t.free && tab_ok_x(img, t)
}

} // verus!
