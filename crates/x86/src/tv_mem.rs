//! The memory of a call in `tv` (docs/x86/design.md §8): the regions its reference parameters point to, which of them it may write
//! (`x`, an exclusive one), and its writes outside its own stack since the last cut (`Wr`), over the memory at that cut (`Rho::mem`).
use crate::abi::Layout;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, put_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_sym::{n_ok, own};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::abi::high;
use vstd::prelude::*;

verus! {

/// The length of a region: the word register `r` holds at entry, fixed, or one value that is no array. `Rom`: no parameter's region but
/// a read-only word of the image at offset `at` (`tv_rom`), which holds `v`, or `base + v` if `rel`; `p` is 16, no register. `Arg(k)`: the `k`-th
/// argument word above the return address, which the call only reads: `lay.args[k]`.
#[derive(Clone, Copy)]
pub enum RLen { Reg(usize), Fix(u64), One, Rom { at: u64, v: u64, rel: bool, al: bool }, Arg(usize) }

/// What reference parameter `arg` points to: `len` elements of `w` bytes at the address register `p` holds at entry. `x`: the call
/// may write them (a `&mut`, or the result area, whose `arg` is the parameter count).
#[derive(Clone, Copy)]
pub struct Rg { pub arg: usize, pub p: usize, pub len: RLen, pub w: u8, pub x: bool }

/// The region is what a parameter points to: no word of the image, no argument itself.
pub open spec fn para(g: Rg) -> bool { !(g.len is Rom) && !(g.len is Arg) }

pub open spec fn rg_len(g: Rg, s0: MState) -> u64 { match g.len { RLen::Reg(r) => s0.gpr[r as int], RLen::Fix(n) => n, RLen::One => 1, RLen::Rom { .. } | RLen::Arg(_) => 0 } }

/// `a` is a byte of region `g`.
pub open spec fn rg_has(g: Rg, s0: MState, a: u64) -> bool { s0.gpr[g.p as int] <= a < s0.gpr[g.p as int] + rg_len(g, s0) * g.w }

/// The `w` bytes at image offset `at` are mapped, not writable, and hold `v`, or `base + v`.
pub open spec fn rom_ok(at: u64, v: u64, rel: bool, w: u8, lay: Layout, s0: MState) -> bool {
    &&& n_ok(w) && lay.base + at + w <= 0x1_0000_0000_0000_0000 && (rel ==> w == 8)
    &&& forall|j: int| 0 <= j < w ==> s0.mem.dom().contains(#[trigger] wrap(lay.base + at + j)) && !s0.wr.contains(wrap(lay.base + at + j))
    &&& le_bytes(s0.mem, wrap(lay.base + at), w as nat) == if rel { wrap(lay.base + v) as nat } else { v as nat % bmod(w) }
}

/// Region `g` in the entry state `s0`: it does not wrap, is mapped, and lies off the call's own stack. Its address and length words are
/// those `lay.ptrs` holds. An exclusive one is writable and does not meet the return address.
pub open spec fn rg_ok(g: Rg, lay: Layout, s0: MState) -> bool {
    if let RLen::Rom { at, v, rel, al } = g.len { g.p == 16 && !g.x && rom_ok(at, v, rel, g.w, lay, s0) && (al ==> lay.base % 16 == 0) }
    else if let RLen::Arg(k) = g.len { g.p == 16 && !g.x && g.w == 8 && arg_ok(k as int, lay, s0) }
    else { par_ok(g, lay, s0) }
}

/// The `k`-th argument word is where the caller put it.
pub open spec fn arg_ok(k: int, lay: Layout, s0: MState) -> bool {
    &&& 0 <= k < lay.args.len() && lay.rsp + 16 + 8 * k <= u64::MAX
    &&& forall|a: u64| lay.rsp + 8 + 8 * k <= a < lay.rsp + 16 + 8 * k ==> #[trigger] s0.mem.dom().contains(a)
    &&& le_bytes(s0.mem, (lay.rsp + 8 + 8 * k) as u64, 8) == lay.args[k]
}

pub open spec fn par_ok(g: Rg, lay: Layout, s0: MState) -> bool {
    &&& g.p < 16 && n_ok(g.w) && g.arg < lay.ptrs.len()
    &&& lay.ptrs[g.arg as int].len() >= 1 && lay.ptrs[g.arg as int][0] == s0.gpr[g.p as int]
    &&& g.len matches RLen::Reg(r) ==> r < 16 && lay.ptrs[g.arg as int].len() >= 2 && lay.ptrs[g.arg as int][1] == s0.gpr[r as int]
    &&& s0.gpr[g.p as int] + rg_len(g, s0) * g.w <= 0x1_0000_0000_0000_0000
    &&& forall|a: u64| #[trigger] rg_has(g, s0, a) ==> s0.mem.dom().contains(a) && !own(lay, a)
        && (g.x ==> s0.wr.contains(a) && !(lay.rsp <= a < lay.rsp + 8))
}

/// An exclusive region meets no other.
pub open spec fn apart(gs: Seq<Rg>, s0: MState) -> bool {
    forall|j: int, k: int, a: u64| 0 <= j < gs.len() && 0 <= k < gs.len() && j != k && (#[trigger] gs[k]).x && #[trigger] rg_has(gs[k], s0, a)
        ==> !rg_has(#[trigger] gs[j], s0, a)
}

pub open spec fn rgs_ok(gs: Seq<Rg>, lay: Layout, s0: MState) -> bool {
    (forall|k: int| 0 <= k < gs.len() ==> rg_ok(#[trigger] gs[k], lay, s0)) && apart(gs, s0)
}

/// `a` is a byte the call may write besides its own stack.
pub open spec fn xset(gs: Seq<Rg>, s0: MState, a: u64) -> bool { exists|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && rg_has(gs[k], s0, a) }

/// A write outside the call's stack: the `n` low bytes of term `t` at the address term `at`.
#[derive(Clone, Copy)]
pub struct Wr { pub at: usize, pub n: u8, pub t: usize }

pub open spec fn wr_in(ns: Seq<Node>, w: Wr) -> bool { n_ok(w.n) && w.at < ns.len() && w.t < ns.len() }

pub open spec fn log_in(ns: Seq<Node>, log: Seq<Wr>) -> bool { forall|k: int| 0 <= k < log.len() ==> wr_in(ns, #[trigger] log[k]) }

/// The memory after the writes `log`, the oldest first, on the memory of the last cut.
pub open spec fn lmem(ns: Seq<Node>, q: Rho, log: Seq<Wr>) -> Map<u64, u8>
    decreases log.len(),
{
    if log.len() == 0 { q.mem } else {
        let w = log.last();
        put_bytes(lmem(ns, q, log.drop_last()), val(ns, q, w.at), w.n as nat, val(ns, q, w.t) as nat)
    }
}

/// What `may` allows the machine allows: the bytes are mapped, those to be written writable, and not the return address.
pub open spec fn may_ok(may: ISet<(u64, bool)>, lay: Layout, s0: MState) -> bool {
    forall|b: u64, w: bool| #[trigger] may.contains((b, w)) ==> s0.mem.dom().contains(b) && may.contains((b, false)) && (w ==> s0.wr.contains(b) && !(lay.rsp <= b < high(lay)))
}

/// Byte `a` is private to the call: on its stack, and of no object that `may` speaks of.
pub open spec fn priv_at(may: ISet<(u64, bool)>, lay: Layout, a: u64) -> bool { own(lay, a) && !may.contains((a, false)) }

/// `s` holds, but in the private bytes, the memory of the last cut with the writes `log`, and what the call may not write is as at entry.
pub open spec fn mem_now(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, log: Seq<Wr>, s: MState) -> bool {
    &&& forall|a: u64| !priv_at(q.may, lay, a) ==> #[trigger] s.mem[a] == lmem(ns, q, log)[a]
    &&& same_off(q.gs, q.may, lay, s0, s.mem)
}

/// `mem` is the entry's outside the call's stack and what it may write.
pub open spec fn same_off(gs: Seq<Rg>, may: ISet<(u64, bool)>, lay: Layout, s0: MState, mem: Map<u64, u8>) -> bool {
    forall|a: u64| !own(lay, a) && !xset(gs, s0, a) && !may.contains((a, true)) ==> #[trigger] mem[a] == s0.mem[a]
}

pub proof fn lemma_lmem_ext(a: Arena, b: Arena, q: Rho, log: Seq<Wr>)
    requires ext(a, b), log_in(a.ns@, log),
    ensures lmem(b.ns@, q, log) == lmem(a.ns@, q, log), log_in(b.ns@, log),
    decreases log.len(),
{
    assert forall|k: int| 0 <= k < log.len() implies wr_in(b.ns@, #[trigger] log[k]) by { assert(wr_in(a.ns@, log[k])); }
    if log.len() > 0 {
        let w = log.last();
        assert(wr_in(a.ns@, log[log.len() - 1]));
        assert forall|k: int| 0 <= k < log.drop_last().len() implies wr_in(a.ns@, #[trigger] log.drop_last()[k]) by { assert(wr_in(a.ns@, log[k])); }
        lemma_lmem_ext(a, b, q, log.drop_last());
        lemma_ext_val(a, b, q, w.at);
        lemma_ext_val(a, b, q, w.t);
    }
}

/// A byte that may not be written is not one the call may write.
pub proof fn lemma_xset(gs: Seq<Rg>, lay: Layout, s0: MState, a: u64)
    requires rgs_ok(gs, lay, s0), xset(gs, s0, a),
    ensures s0.wr.contains(a), s0.mem.dom().contains(a), !own(lay, a), !(lay.rsp <= a < lay.rsp + 8),
{
    let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && rg_has(gs[k], s0, a);
    assert(rg_ok(gs[k], lay, s0));
}

} // verus!
