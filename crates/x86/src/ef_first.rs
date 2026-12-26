//! **The first pair is at a cut** (docs/x86/calls.md §2.4): `rt_start` is entered with its two arguments in registers, nothing on its stack and none of its locals seen by others.
//! That is a node of terms, `begins`, from which the entry's cut is an arrival like any other (`ef_cut::thm_arrive`), so the relation of the pieces takes the run up there:
//! the second half of `ef_known::taken_up`. The allocator is not yet set up (`We::heap` is false).
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, high, off_image};
use crate::ef_act::*;
use crate::ef_arrive::*;
use crate::ef_bare::*;
use crate::ef_begin::*;
use crate::ef_callee::sizes;
use crate::ef_cut::*;
use crate::ef_dest_x::ids_in_x;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{laid, locs_of, rel};
use crate::ef_known::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_ours::ours;
#[cfg(verus_keep_ghost)]
use crate::ef_place::owned;
#[cfg(verus_keep_ghost)]
use crate::ef_one::lone_below;
use crate::ef_seg::*;
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{frozen, mem_rep, ptr_rep, seen, Known, Lie};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, lemma_holds};
use crate::mem_img::holds_x;
#[cfg(verus_keep_ghost)]
use crate::mem_run::code_in;
use crate::mem_run::Fix;
use crate::rt_boot::Boot;
#[cfg(verus_keep_ghost)]
use crate::rt_boot::{boot_img, boot_ret, recs_in, RECS};
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::put;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::lemma_wrap_id;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::whole::*;
use ctmir::mir::*;
#[allow(unused_imports)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::lemma_enc_pv;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::init_bytes;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
use ctmir::sem_eff_xb::*;
use ctmir::sem_eff_xm::*;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
#[cfg(verus_keep_ghost)]
use crate::step::Ctx;
#[cfg(verus_keep_ghost)]
use crate::elf::code_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::cap;
use vstd::prelude::*;

verus! {

// ---- what is asked of the table ----

/// `funs[f]` is the code of `rt_start`, `insts[i]`, and `stk` bytes of stack are enough for it and all that it calls.
pub open spec fn root_ok(t: Tab, bt: Boot, f: int, i: nat, stk: nat) -> bool {
    let u = t.funs[f];
    &&& 0 <= f < t.funs.len() && u.inst == i && u.g.sym == bt.main && u.never && u.area is None && fun_ok(u) && argc(u.g.gs@) == 0
    &&& stk % 8 == 0 && down(u, 0) <= stk && u.g.sym != OUT
}

/// The image has the code of every function.
pub open spec fn codes_in(img: Image, t: Tab) -> bool { forall|f: int| 0 <= f < t.funs.len() ==> #[trigger] code_at(img, t, f) }

pub open spec fn code_at(img: Image, t: Tab, f: int) -> bool { holds(img, t.funs[f].g.sym, t.funs[f].g.code@) }

/// What the image, the constants and the table are.
#[verifier::opaque]
pub open spec fn ready(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat) -> bool {
    &&& begin_ok(m, bt, i) && known_ok(img, m, c, k, bt.recs) && boot_img(img, bt) && root_ok(t, bt, f, i, stk) && codes_in(img, t)
    &&& forall|f: int| 0 <= f < t.funs.len() ==> all_fixed(img, (#[trigger] t.funs[f]).g.gs@)
}

// ---- the node ----

pub spec const V_RDI: int = V_GPR + 7;
pub spec const V_RSI: int = V_GPR + 6;

/// The first terms are the entry's variables, and the machine's state is that of an entry.
pub open spec fn fresh(u: Fun, ns: Seq<Node>, m: MS) -> bool {
    &&& ns.len() >= V_CUT && forall|k: int| 0 <= k < V_CUT ==> #[trigger] ns[k] == Node::Var(k as usize)
    &&& m.g@.len() == 16 && forall|r: int| 0 <= r < 16 ==> #[trigger] m.g@[r] == reg0(r)
    &&& m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && m.stk@.len() == 0 && m.log@.len() == 0 && m.x@.len() == 0 && m.hs@ == u.hs@ && m.pc == u.g.sym
}

/// The entry's variable that a register holds: `rsp`'s is the one that places are counted from.
pub open spec fn reg0(r: int) -> int { if r == 4 { V_RSP as int } else { V_GPR + r } }

/// The two arguments: the records' address in `rdi`, the mode in `rsi`.
pub open spec fn two(j: int) -> Ck { if j == 1 { Ck { n: 8, k: CK::Word(V_RDI as usize) } } else { Ck { n: 8, k: CK::Int(V_RSI as usize) } } }

/// MIR's state: one activation at its first block, all its locals private; `ps`: the places that they may get.
pub open spec fn opened(i: nat, zs: Seq<(usize, u64)>, ps: Seq<u64>, st: SSt) -> bool {
    &&& st.log@.len() == 0 && st.frs@.len() == 1 && st.obs@.len() == zs.len() && st.mark.1 >= zs.len() && ps.len() == zs.len()
    &&& ({ let f = st.frs@[0]; f.inst == i && f.bb == 0 && !f.out && f.dest is None && f.next is None && f.locs@.len() == zs.len() && forall|j: int| 0 <= j < zs.len() ==> #[trigger] f.locs@[j] == LK::Priv(j as usize) })
    &&& forall|j: int| 0 <= j < zs.len() ==> {
        let o = #[trigger] st.obs@[j];
        o.live && o.al == zs[j].1 && o.pos == ps[j] && o.cs@ == seq![if j == 1 || j == 2 { two(j) } else { Ck { n: zs[j].0, k: CK::Un } }]
    }
}

pub open spec fn begins(m: MirCrate, u: Fun, i: nat, zs: Seq<(usize, u64)>, ps: Seq<u64>, ns: Seq<Node>, ms: MS, st: SSt) -> bool {
    fresh(u, ns, ms) && opened(i, zs, ps, st) && sizes_of(m, m.insts@[i as int].body->Some_0, zs) && zs.len() <= usize::MAX
}

// ---- how the piece before it began ----

pub open spec fn lay0(u: Fun, bt: Boot, x: Start) -> Layout { Layout { base: x.base, fs: x.fs, ret: boot_ret(bt, x.base), rsp: x.s.gpr[4], stk: u.g.stk, ptrs: seq![], args: seq![] } }

pub open spec fn vars0(lay: Layout, s: MState) -> Seq<u64> {
    Seq::new(V_CUT as nat, |i: int| if i == V_BASE { lay.base } else if i == V_FS { lay.fs } else if i == V_RET { lay.ret } else if i == V_RSP { lay.rsp } else if V_GPR <= i < V_GPR + 16 { s.gpr[i - V_GPR] } else { 0 })
}

/// The run: the stack is what `at_main` gives.
pub open spec fn we0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, stk: nat, x: Start) -> We {
    We { kn: known_of(k, bt.recs), glob: fx0(c).glob, f: first(m), floor: (x.s.gpr[4] - stk) as u64, top: (x.s.gpr[4] + 8) as u64, img, base: x.base, heap: false }
}

pub open spec fn v0(m: MirCrate, we: We, bt: Boot, mem: Mem, n: nat) -> Vw { Vw { kn: we.kn, mem, l: lie0(m, bt.recs as nat), ob: Seq::new(n, |j: int| first(m) + j as nat) } }

pub open spec fn bk1(t: Tab, f: int, m: MirCrate, we: We, w: Side, bt: Boot, x: Start, mem: Mem) -> Bk {
    let (u, lay) = (t.funs[f], lay0(t.funs[f], bt, x));
    Bk {
        z: Fix { at: (lay.base + u.g.sym) as u64, bs: u.g.code@, ..w.z }, lay, q: Rho { vars: vars0(lay, x.s), mem: x.s.mem, gs: u.g.gs@, ..rho0() }, s0: x.s, k: 0, low: seq![], io: seq![], kn: we.kn, f: we.f,
        mem0: mem, l0: lie0(m, bt.recs as nat), rest: ISet::empty(), since: first(m), lent: ISet::empty(), sees: u.sees, back: (None, None), floor: we.floor,
    }
}

pub open spec fn bk0(t: Tab, f: int, m: MirCrate, we: We, w: Side, bt: Boot, x: Start, v: Vw) -> Bk {
    let (b1, hs) = (bk1(t, f, m, we, w, bt, x, v.mem), t.funs[f].hs@);
    Bk { q: Rho { may: may_next(b1, hs, v), lv: lv_next(b1, hs), ..b1.q }, ..b1 }
}

// ---- the stack ----

/// The stack is mapped, may be written, and is none of the records.
proof fn lemma_stack0(img: Image, bt: Boot, stk: nat, x: Start, y: u64)
    requires at_main(img, bt, stk, x), boot_img(img, bt), x.base == 0, x.s.gpr[4] - stk <= y < x.s.gpr[4] + 8,
    ensures x.s.wr.contains(y), x.s.mem.dom().contains(y), !(bt.recs <= y < bt.recs + 4096),
{
    hide(loaded);
    let lo = x.s.gpr[4] - stk;
    lemma_wrap_id(y);
    assert(wrap(lo as u64 + (y - lo)) == y);
    let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] recs_in(img.segs@[k], bt.recs);
    assert(crate::abi_pass::disjoint(lo, (stk + 8) as int, x.base + img.segs@[k].vaddr, img.segs@[k].memsz as int));
}

/// What others see at the start: the records.
proof fn lemma_seen0(m: MirCrate, mem: Mem, recs: u64, k: nat, y: u64)
    requires on_obj(mem, lie0(m, recs as nat), k, y), mem.objs[m.allocs@.len() as int].size == 4096,
    ensures k == m.allocs@.len(), recs <= y < recs + 4096,
{
}

/// What the pieces ask of the pair at the start (`ef_known::thm_first_rel`).
pub open spec fn related(m: MirCrate, we: We, bt: Boot, x: Start, mem: Mem, n: nat) -> bool {
    &&& rel(we.kn, mem, lie0(m, bt.recs as nat), x.s, first(m), Seq::new(n, |j: int| first(m) + j as nat)) && twins(we.kn, mem, x.s.mem) && lone_below(mem, first(m))
    &&& mem.objs.len() == first(m) + n && mem.objs[m.allocs@.len() as int] == (Obj { addr: bt.recs as nat, size: 4096, align: 8, live: true, kind: OKind::Global, wr: true, bytes: Seq::new(4096, |_i: int| AB::By(0, None)) })
    &&& anchored(we.kn, mem, we.glob) && mem.maps.len() == 0
}

/// The start as the lemmas below take it: `w`, `we` and `v` are its.
pub open spec fn start_ok(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat, x: Start, mem: Mem, n: nat) -> bool {
    ready(img, m, c, k, bt, t, f, i, stk) && at_main(img, bt, stk, x) && x.base == 0 && related(m, we0(img, m, c, k, bt, stk, x), bt, x, mem, n)
}

/// Where the objects that others see are, and the holes: neither meets the other.
#[verifier::spinoff_prover]
proof fn lemma_where0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat, x: Start, mem: Mem, n: nat)
    requires start_ok(img, m, c, k, bt, t, f, i, stk, x, mem, n),
    ensures ({
        let (we, l, s) = (we0(img, m, c, k, bt, stk, x), lie0(m, bt.recs as nat), x.s);
        &&& we.floor + t.funs[f].need <= s.gpr[4] && s.gpr[4] + 8 == we.top && we.floor % 8 == 0 && we.top % 8 == 0 && fun_ok(t.funs[f])
        &&& stack_there(we, s) && mem_rep(we.kn, mem, l, s)
        &&& forall|j: nat, y: u64| #[trigger] on_obj(mem, l, j, y) ==> j < first(m) && !(we.floor <= y < we.top) && s.mem.dom().contains(y) && s.wr.contains(y)
        &&& forall|j: nat, a: nat, y: u64| #[trigger] on_copy(we.kn, mem, j, a, y) ==> s.mem.dom().contains(y) && !s.wr.contains(y)
    }),
{
    reveal(ready);
    let we = we0(img, m, c, k, bt, stk, x);
    let (kn, l, s) = (we.kn, lie0(m, bt.recs as nat), x.s);
    lemma_down_need(t.funs[f], 0);
    assert forall|y: u64| we.floor <= y < we.top implies #[trigger] s.wr.contains(y) && s.mem.dom().contains(y) && !(bt.recs <= y < bt.recs + 4096) by { lemma_stack0(img, bt, stk, x, y); }
    assert forall|j: nat, y: u64| #[trigger] on_obj(mem, l, j, y) implies j < first(m) && !(we.floor <= y < we.top) && s.mem.dom().contains(y) && s.wr.contains(y) by {
        lemma_seen0(m, mem, bt.recs, j, y);
        assert(crate::rt_boot::zero_at(s, y));
    }
    assert forall|j: nat, a: nat, y: u64| #[trigger] on_copy(kn, mem, j, a, y) implies s.mem.dom().contains(y) && !s.wr.contains(y) by {
        crate::eff_abi::lemma_copy_full(kn, mem, l, s, j, a, y);
        crate::ef_call::lemma_copy_ro(kn, mem, l, s, j, a, y);
    }
}

/// What the run may touch from here on is mapped, what it may write is writable, and none of it is on the stack but the holes.
#[verifier::spinoff_prover]
proof fn lemma_may0(t: Tab, f: int, m: MirCrate, we: We, w: Side, bt: Boot, x: Start, v: Vw)
    requires
        v.l == lie0(m, bt.recs as nat), v.kn == we.kn, we.floor + t.funs[f].need <= x.s.gpr[4], x.s.gpr[4] + 8 == we.top, we.floor % 8 == 0, we.top % 8 == 0, fun_ok(t.funs[f]), stack_there(we, x.s), mem_rep(we.kn, v.mem, v.l, x.s),
        forall|j: nat, y: u64| #[trigger] on_obj(v.mem, v.l, j, y) ==> !(we.floor <= y < we.top) && x.s.mem.dom().contains(y) && x.s.wr.contains(y),
        forall|j: nat, a: nat, y: u64| #[trigger] on_copy(v.kn, v.mem, j, a, y) ==> x.s.mem.dom().contains(y) && !x.s.wr.contains(y),
    ensures ({
        let (b, hs) = (bk0(t, f, m, we, w, bt, x, v), t.funs[f].hs@);
        &&& may_ok(b.q.may, b.lay, b.s0) && holes_ok(hs, b.q.may, b.lay) && may_has(b, hs) && lv_in(b, hs) && lv_has(b) && deep(we, b) && reach(b, v)
    }),
{
    hide(mem_rep);
    let (u, hs) = (t.funs[f], t.funs[f].hs@);
    let (b, b1) = (bk0(t, f, m, we, w, bt, x, v), bk1(t, f, m, we, w, bt, x, v.mem));
    let (l, s, mem) = (v.l, x.s, v.mem);
    assert(b.q.may =~= may_next(b, hs, v)) by { assert forall|y: u64| #[trigger] free(b, y) == free(b1, y) by {} }
    assert forall|y: u64| #[trigger] in_hole(hs, b.lay, y) implies we.floor <= y < b.lay.rsp by {
        let j = choose|j: int| 0 <= j < hs.len() && b.lay.rsp - (#[trigger] hs[j]).off <= y < b.lay.rsp - hs[j].off + hs[j].n;
        assert(hs[j].n <= hs[j].off <= u.g.stk);
    }
    assert forall|y: u64, wr: bool| #[trigger] b.q.may.contains((y, wr)) implies s.mem.dom().contains(y) && b.q.may.contains((y, false)) && (wr ==> s.wr.contains(y) && !(b.lay.rsp <= y < high(b.lay))) by {
        if in_hole(hs, b.lay, y) { assert(s.wr.contains(y)); }
        else if exists|j: nat| #[trigger] on_obj(mem, l, j, y) && (wr ==> mem.objs[j as int].wr) { let j = choose|j: nat| #[trigger] on_obj(mem, l, j, y) && (wr ==> mem.objs[j as int].wr); assert(on_obj(mem, l, j, y)); }
    }
    assert(holes_ok(hs, b.q.may, b.lay)) by {
        assert forall|y: u64| own(b.lay, y) && #[trigger] b.q.may.contains((y, false)) implies in_hole(hs, b.lay, y) by { assert(s.wr.contains(y)); }
    }
    lemma_may_free(we, b, hs, v);
    assert(reach(b, v)) by {
        assert forall|j: nat, y: u64| #[trigger] on_obj(mem, l, j, y) implies b.q.may.contains((y, false)) && b.q.lv.contains(y) && (mem.objs[j as int].wr ==> b.q.may.contains((y, true))) && (b.lent.contains(y) ==> j >= b.since && b.sees) by {
            reveal(ours);
        }
        assert forall|j: nat, a: nat, y: u64| #[trigger] on_copy(v.kn, mem, j, a, y) implies b.q.may.contains((y, false)) && b.q.lv.contains(y) && !b.lent.contains(y) by { reveal(ours); }
    }
    assert(deep(we, b));
    assert(lv_in(b, hs) && lv_has(b));
}

/// Of the function that the run begins in.
proof fn lemma_root(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat)
    requires ready(img, m, c, k, bt, t, f, i, stk),
    ensures root_ok(t, bt, f, i, stk), begin_ok(m, bt, i), known_ok(img, m, c, k, bt.recs), forall|f: int| 0 <= f < t.funs.len() ==> all_fixed(img, (#[trigger] t.funs[f]).g.gs@),
{
    hide(begin_ok);
    hide(known_ok);
    hide(root_ok);
    reveal(ready);
}

/// The code of every function is there.
proof fn lemma_text0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat, x: Start, mem: Mem, n: nat, w: Side, g: int)
    requires ready(img, m, c, k, bt, t, f, i, stk), loaded(img, 0, x.s), x.base == 0, w.z.ctx == (Ctx { fs: x.fs, code: code_of(img, x.base) }), 0 <= g < t.funs.len(),
    ensures text(t, bk0(t, f, m, we0(img, m, c, k, bt, stk, x), w, bt, x, v0(m, we0(img, m, c, k, bt, stk, x), bt, mem, n)), g),
{
    reveal(ready);
    let b = bk0(t, f, m, we0(img, m, c, k, bt, stk, x), w, bt, x, v0(m, we0(img, m, c, k, bt, stk, x), bt, mem, n));
    assert(code_at(img, t, g));
    lemma_wrap_id(t.funs[g].g.sym);
    lemma_holds(img, t.funs[g].g.sym, fix_of(t, b, g), 0, x.s);
}

/// **The machine is in the state of an entry.**
#[verifier::spinoff_prover]
proof fn lemma_mac0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat, x: Start, mem: Mem, n: nat, w: Side, ns: Seq<Node>, ms: MS, p: Pt)
    requires
        start_ok(img, m, c, k, bt, t, f, i, stk, x, mem, n), fresh(t.funs[f], ns, ms), p.s == x.s, p.k == 0,
        w.z == (Fix { ctx: Ctx { fs: x.fs, code: code_of(img, x.base) }, e: x.e, ret: boot_ret(bt, x.base), rsp0: x.s.gpr[4], sp: 0, at: 0, bs: seq![] }),
    ensures ({
        let we = we0(img, m, c, k, bt, stk, x);
        let b = bk0(t, f, m, we, w, bt, x, v0(m, we, bt, mem, n));
        mac_ok(w, t.funs[f].g, ns, ms, b, p) && no_x(b.q.gs) && pinned(b)
    }),
{
    lemma_root(img, m, c, k, bt, t, f, i, stk);
    let we = we0(img, m, c, k, bt, stk, x);
    let (u, v, hs) = (t.funs[f], v0(m, we, bt, mem, n), t.funs[f].hs@);
    let b = bk0(t, f, m, we, w, bt, x, v);
    lemma_where0(img, m, c, k, bt, t, f, i, stk, x, mem, n);
    lemma_may0(t, f, m, we, w, bt, x, v);
    lemma_text0(img, m, c, k, bt, t, f, i, stk, x, mem, n, w, f);
    lemma_down_need(u, 0);
    assert(all_words(t, we)) by { reveal(all_words); }
    lemma_at_hand(t, we, f, b.lay, b.s0);
    assert forall|y: u64| we.floor <= y < we.top implies #[trigger] x.s.wr.contains(y) && x.s.mem.dom().contains(y) by {}
    assert(writable(x.s, (b.lay.rsp - b.lay.stk) as u64, b.lay.stk as nat)) by {
        assert forall|j: int| 0 <= j < b.lay.stk implies x.s.wr.contains(#[trigger] wrap((b.lay.rsp - b.lay.stk) as u64 + j)) by { lemma_wrap_id((b.lay.rsp - b.lay.stk + j) as u64); }
    }
    assert forall|a: u64| b.lay.rsp - b.lay.stk <= a < b.lay.rsp + 8 implies #[trigger] x.s.mem.dom().contains(a) by { assert(x.s.wr.contains(a)); }
    assert(pin(b.q, b.lay, b.s0)) by {
        assert forall|j: int| 0 <= j < 16 implies #[trigger] b.q.vars[V_GPR + j] == x.s.gpr[j] by {}
    }
    assert forall|r: int| 0 <= r < 16 implies x.s.gpr[r] == val(ns, b.q, #[trigger] ms.g@[r]) by { assert(ns[V_GPR + r] == Node::Var((V_GPR + r) as usize)); assert(b.q.vars[V_GPR + r] == x.s.gpr[r]); }
    assert(lmem(ns, b.q, ms.log@) == b.q.mem);
    assert(mrel(ns, b.q, b.lay, b.s0, ms, p.s));
    lemma_wrap_id((b.lay.base + ms.pc) as u64);
    lemma_pinned(w, u.g, ns, ms, b, p);
}

/// The two arguments are what the registers hold.
proof fn lemma_two(m: MirCrate, b: Body, v: Vw, ns: Seq<Node>, q: Rho, recs: u64, mode: u64, j: int, ph: nat)
    requires
        ns.len() >= V_CUT, forall|k: int| 0 <= k < V_CUT ==> #[trigger] ns[k] == Node::Var(k as usize), q.vars.len() >= V_CUT, q.vars[V_RDI] == recs, q.vars[V_RSI] == mode, 0 < recs, j == 1 || j == 2,
        m.allocs@.len() < v.mem.objs.len(), v.mem.objs[m.allocs@.len() as int].addr == recs, v.mem.objs[m.allocs@.len() as int].wr, v.l == lie0(m, recs as nat),
    ensures cks_ok(v, ns, q, seq![two(j)], init_bytes(args0(m, recs as nat, mode), j as nat, 8)),
{
    let bs = init_bytes(args0(m, recs as nat, mode), j as nat, 8);
    let cs = seq![two(j)];
    reveal_with_fuel(cks_ok, 2);
    assert(ns[V_RDI] == Node::Var(V_RDI as usize) && ns[V_RSI] == Node::Var(V_RSI as usize));
    if j == 1 {
        let p = obj_pv(recs as nat, m.allocs@.len());
        assert(cap(8) > 0xffff_ffff_ffff_ffff) by (compute);
        lemma_enc_pv(p);
        lemma_wrap_id(recs);
        assert(wrap(recs as nat + p.addr - recs as nat) == recs);
        assert(ptr_rep(v.kn, v.mem, v.l, p, recs as nat));
        assert(bs == enc_pv(p));
        crate::ef_reads::lemma_ptr_word(v, bs, recs);
        assert(val(ns, q, V_RDI as usize) == recs);
    } else {
        crate::ef_callee::lemma_enc_bytes(mode, 8);
        assert(bs == enc(mode as nat, 8, None));
        assert(val(ns, q, V_RSI as usize) == mode);
    }
    assert(bs.take(8) =~= bs && bs.skip(8) =~= seq![]);
    assert(cs.drop_first() =~= seq![]);
}

/// The private objects are the locals.
#[verifier::spinoff_prover]
proof fn lemma_obs0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat, x: Start, zs: Seq<(usize, u64)>, ps: Seq<u64>, w: Side, ns: Seq<Node>, ms: MS, st: SSt, p: Pt)
    requires
        begins(m, t.funs[f], i, zs, ps, ns, ms, st), start_ok(img, m, c, k, bt, t, f, i, stk, x, p.c.mem, zs.len()), p == first_pt(m, fx0(c), bt, i, x, seat_at(m, c, i, ps, x.s.gpr[4])),
    ensures ({
        let we = we0(img, m, c, k, bt, stk, x);
        let v = v0(m, we, bt, p.c.mem, zs.len());
        obs_ok(v, ns, bk0(t, f, m, we, w, bt, x, v).q, st.obs@)
    }),
{
    lemma_root(img, m, c, k, bt, t, f, i, stk);
    let we = we0(img, m, c, k, bt, stk, x);
    let (v, body, at, n0) = (v0(m, we, bt, p.c.mem, zs.len()), m.insts@[i as int].body->Some_0, seat_at(m, c, i, ps, x.s.gpr[4]), first(m));
    let q = bk0(t, f, m, we, w, bt, x, v).q;
    assert forall|j: int| 0 <= j < st.obs@.len() implies private(v.mem, v.l, #[trigger] v.ob[j]) && v.mem.objs[v.ob[j] as int].live && v.mem.objs[v.ob[j] as int].align == st.obs@[j].al
        && cks_ok(v, ns, q, st.obs@[j].cs@, v.mem.objs[v.ob[j] as int].bytes) && lies(sp0(q), v.mem.objs[v.ob[j] as int], st.obs@[j].pos) by {
        let o = v.mem.objs[n0 + j];
        assert(v.ob[j] == n0 + j);
        assert(o == local0(m, body, at, bt.recs as nat, x.s.gpr[6], j)) by { reveal(main_mem_len); lemma_main_len(m, env_fx(fx0(c)), bt.recs as nat); }
        assert(szal(m, body.locals@[j].ty) == Some((zs[j].0 as nat, zs[j].1 as nat)));
        if j == 1 || j == 2 { lemma_two(m, body, v, ns, q, bt.recs, x.s.gpr[6], j, 0); } else {
            reveal_with_fuel(cks_ok, 2);
            let bs = blank(zs[j].0 as nat);
            assert(o.bytes == bs);
            assert(bs.take(zs[j].0 as int) =~= bs && bs.skip(zs[j].0 as int) =~= seq![]);
            assert(st.obs@[j].cs@.drop_first() =~= seq![]);
        }
        lemma_seat_lies(m, c, i, ps, x.s.gpr[4], j, zs[j].1 as nat);
    }
}

pub open spec fn main_mem_len(m: MirCrate, e: EEnv, recs: nat) -> bool { main_mem(m, e, recs).objs.len() == first(m) }

proof fn lemma_main_len(m: MirCrate, e: EEnv, recs: nat)
    ensures main_mem_len(m, e, recs),
{
}

/// MIR has local `j` where a page has the place it may get.
proof fn lemma_seat_lies(m: MirCrate, c: XEnv, i: nat, ps: Seq<u64>, rsp: u64, j: int, al: nat)
    requires 0 <= j < ps.len(), j < m.insts@[i as int].body->Some_0.locals@.len(), loc_al(m, m.insts@[i as int].body->Some_0, j) == al,
    ensures ps[j] > 0 && al > 0 && down_by(rsp, ps[j]) as nat % al == 0 ==> slot(seat_at(m, c, i, ps, rsp), first(m) + j as nat) % 4096 == down_by(rsp, ps[j]) as nat % 4096,
{
    let k = first(m) + j as nat;
    let a = seat_at(m, c, i, ps, rsp)(k);
    if ps[j] > 0 && al > 0 && down_by(rsp, ps[j]) as nat % al == 0 {
        assert(a == down_by(rsp, ps[j]) as nat % 4096);
        assert(BASE % 4096 == 0 && SLOT % 4096 == 0) by (compute);
        assert((BASE + k * SLOT + a) % 4096 == a % 4096) by (nonlinear_arith) requires BASE % 4096 == 0, SLOT % 4096 == 0;
        assert(a % 4096 == a);
    }
}

/// Nothing has happened yet, and the private objects are the locals.
proof fn lemma_calm0(t: Tab, f: int, m: MirCrate, we: We, w: Side, bt: Boot, x: Start, v: Vw, n: nat)
    requires v == v0(m, we, bt, v.mem, n), laid(v.mem, v.l, first(m), Seq::new(n, |j: int| first(m) + j as nat)), forall|j: nat, y: u64| #[trigger] on_obj(v.mem, v.l, j, y) ==> j < first(m),
    ensures calm(bk0(t, f, m, we, w, bt, x, v), v),
{
    let (b, all) = (bk0(t, f, m, we, w, bt, x, v), Seq::new(n, |j: int| first(m) + j as nat));
    assert(owned(v)) by {
        reveal(owned);
        assert forall|j: int| 0 <= j < v.ob.len() implies (#[trigger] v.ob[j]) < v.mem.objs.len() && v.mem.objs[v.ob[j] as int].kind is Stack by { assert(all[j] == v.ob[j]); }
    }
    lemma_lows_same(b.low, b.mem0, v.mem);
}

/// **MIR is in the state of the entry's block.**
#[verifier::spinoff_prover]
proof fn lemma_mir0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat, x: Start, zs: Seq<(usize, u64)>, ps: Seq<u64>, w: Side, ns: Seq<Node>, ms: MS, st: SSt, p: Pt)
    requires
        begins(m, t.funs[f], i, zs, ps, ns, ms, st), start_ok(img, m, c, k, bt, t, f, i, stk, x, p.c.mem, zs.len()), p == first_pt(m, fx0(c), bt, i, x, seat_at(m, c, i, ps, x.s.gpr[4])),
        w.z == (Fix { ctx: Ctx { fs: x.fs, code: code_of(img, x.base) }, e: x.e, ret: boot_ret(bt, x.base), rsp0: x.s.gpr[4], sp: 0, at: 0, bs: seq![] }),
    ensures ({
        let we = we0(img, m, c, k, bt, stk, x);
        let v = v0(m, we, bt, p.c.mem, zs.len());
        mir_ok(ns, st, bk0(t, f, m, we, w, bt, x, v), v, p)
    }),
{
    lemma_root(img, m, c, k, bt, t, f, i, stk);
    let we = we0(img, m, c, k, bt, stk, x);
    let v = v0(m, we, bt, p.c.mem, zs.len());
    let b = bk0(t, f, m, we, w, bt, x, v);
    lemma_mac0(img, m, c, k, bt, t, f, i, stk, x, p.c.mem, zs.len(), w, ns, ms, p);
    lemma_where0(img, m, c, k, bt, t, f, i, stk, x, p.c.mem, zs.len());
    lemma_may0(t, f, m, we, w, bt, x, v);
    lemma_obs0(img, m, c, k, bt, t, f, i, stk, x, zs, ps, w, ns, ms, st, p);
    let all = Seq::new(zs.len(), |j: int| first(m) + j as nat);
    assert(p.c.stk.len() == 1 && p.c.stk[0].locs =~= all);
    lemma_one_locs(p.c.stk[0]);
    assert(p.c.stk =~= seq![p.c.stk[0]]);
    assert(lmem(ns, b.q, st.log@) == x.s.mem);
    assert(crate::ef_seg::kept(ns, st, b));
    assert(told_own(v, p.ch.nu, ns, b.q, st.obs@)) by { reveal(told_own); }
    lemma_calm0(t, f, m, we, w, bt, x, v, zs.len());
    assert(virt(cx_of(b, v), ns, b.q, st.log@) == x.s);
    assert(p.c.stk.take(0) =~= seq![]);
    assert(fr_ok(v, ns, b.q, st.frs@[0], p.c.stk[0]));
    assert(st_ok(cx_of(b, v), ns, b.q, st, p.c));
    assert(settled(b.f, v, p.ch, p.c)) by { lemma_main_len(m, env_fx(fx0(c)), bt.recs as nat); }
}

proof fn lemma_one_locs(f: EFr)
    ensures locs_of(seq![f]) == f.locs,
{
    reveal_with_fuel(locs_of, 2);
    assert(seq![f].drop_last() =~= seq![]);
    assert(locs_of(seq![f]) =~= f.locs);
}

/// The records alone are seen, off the stack, and nothing was mapped.
#[verifier::spinoff_prover]
proof fn lemma_cold0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat, x: Start, mem: Mem, n: nat)
    requires start_ok(img, m, c, k, bt, t, f, i, stk, x, mem, n),
    ensures cold(we0(img, m, c, k, bt, stk, x), mem, lie0(m, bt.recs as nat)),
{
    hide(known_ok);
    hide(at_main);
    hide(rel);
    reveal(ready);
    reveal(cold);
    let we = we0(img, m, c, k, bt, stk, x);
    assert(x.s.gpr[4] >= stk && x.s.gpr[4] + 8 <= u64::MAX) by { reveal(at_main); }
    assert forall|y: u64| we.kn.recs <= y < we.kn.recs + 4096 implies !#[trigger] on_stack(we, y) by { if on_stack(we, y) { lemma_stack0(img, bt, stk, x, y); } }
}

/// **A piece may begin there**: nothing waits, and the stack is all there.
#[verifier::spinoff_prover]
proof fn lemma_begun0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, f: int, i: nat, stk: nat, x: Start, mem: Mem, n: nat, w: Side, stk0: Seq<EFr>)
    requires
        start_ok(img, m, c, k, bt, t, f, i, stk, x, mem, n), stk0.len() == 1, stk0[0].dest is None, stk0[0].next is None,
        w.z == (Fix { ctx: Ctx { fs: x.fs, code: code_of(img, x.base) }, e: x.e, ret: boot_ret(bt, x.base), rsp0: x.s.gpr[4], sp: 0, at: 0, bs: seq![] }),
    ensures ({
        let we = we0(img, m, c, k, bt, stk, x);
        begun(t, we, f as nat, bk0(t, f, m, we, w, bt, x, v0(m, we, bt, mem, n)))
    }),
{
    lemma_root(img, m, c, k, bt, t, f, i, stk);
    let we = we0(img, m, c, k, bt, stk, x);
    let v = v0(m, we, bt, mem, n);
    let (u, b, hs) = (t.funs[f], bk0(t, f, m, we, w, bt, x, v), t.funs[f].hs@);
    lemma_where0(img, m, c, k, bt, t, f, i, stk, x, mem, n);
    lemma_may0(t, f, m, we, w, bt, x, v);
    assert forall|g: int| 0 <= g < t.funs.len() implies #[trigger] text(t, b, g) by { lemma_text0(img, m, c, k, bt, t, f, i, stk, x, mem, n, w, g); }
    lemma_down_need(u, 0);
    assert(times(b.low, u.inst as nat) == 0);
    assert(all_words(t, we)) by { reveal(all_words); }
    assert(stands(t, we, f as nat, b.lay, b.q.vars, b.lent, b.since, 0)) by { reveal(stands); }
    lemma_cold0(img, m, c, k, bt, t, f, i, stk, x, mem, n);
    assert(footing(t, we, f as nat, b));
    let acts = Seq::<Act>::empty();
    let z = me(f as nat, b);
    assert(chain(t, acts, z)) by { reveal(chain); reveal(rooted); }
    assert(waits(t, acts, z, b.kn, b.mem0, b.l0, stk0, b.s0.mem)) by { reveal(waits); }
    assert(olds_wait(t, acts, b.kn, b.l0.heap, b.s0.mem)) by { reveal(olds_wait); }
    assert(b.rest =~= rest_of(acts) && b.lent =~= lent_of(t, acts));
    crate::ef_call::lemma_may_made(bk1(t, f, m, we, w, bt, x, mem), hs, v);
    assert(b.low =~= stk0.take(0));
    assert(starts(t, acts, z, hs, b, stk0));
    assert(all_stood(t, we, acts));
    assert(begun(t, we, f as nat, b)) by { reveal(begun); }
}

// ---- the theorem ----

/// What the check shows: a node that `begins` says of is the cut `cut`.
pub open spec fn opens_at(m: MirCrate, t: Tab, cut: Stop, i: nat, ps: Seq<u64>) -> bool {
    exists|zs: Seq<(usize, u64)>, a: Arena, ms: MS, st: SSt, ids: Seq<usize>, os: Seq<usize>|
        begins(m, t.funs[cut.f as int], i, zs, ps, a.ns@, ms, st) && #[trigger] joins(t, cut, a.ns@, seq![], ms, st, ids, os) && #[trigger] sizes_of(m, m.insts@[i as int].body->Some_0, zs)
}

/// **From every entry of `rt_start` the first pair is at the cut.**
#[verifier::spinoff_prover]
pub proof fn thm_first(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, t: Tab, cut: Stop, i: nat, stk: nat, ps: Seq<u64>, x: Start)
    requires ready(img, m, c, k, bt, t, cut.f as int, i, stk), opens_at(m, t, cut, i, ps), at_main(img, bt, stk, x),
    ensures ({
        let (w, p) = (side(m, fx0(c), known_of(k, bt.recs), img, bt, x), first_pt(m, fx0(c), bt, i, x, seat_at(m, c, i, ps, x.s.gpr[4])));
        exists|b: Bk, v: Vw| #[trigger] at(t, we0(img, m, c, k, bt, stk, x), w, cut, b, v, p)
    }),
{
    lemma_root(img, m, c, k, bt, t, cut.f as int, i, stk);
    let (w, p) = (side(m, fx0(c), known_of(k, bt.recs), img, bt, x), first_pt(m, fx0(c), bt, i, x, seat_at(m, c, i, ps, x.s.gpr[4])));
    let we = we0(img, m, c, k, bt, stk, x);
    let (zs, a, ms, st, ids, os) = choose|zs: Seq<(usize, u64)>, a: Arena, ms: MS, st: SSt, ids: Seq<usize>, os: Seq<usize>|
        begins(m, t.funs[cut.f as int], i, zs, ps, a.ns@, ms, st) && #[trigger] joins(t, cut, a.ns@, seq![], ms, st, ids, os) && #[trigger] sizes_of(m, m.insts@[i as int].body->Some_0, zs);
    let (f, n, ns) = (cut.f as int, zs.len(), a.ns@);
    assert(x.base == 0) by { reveal(loaded); }
    lemma_related0(img, m, c, k, bt, i, stk, ps, x, n);
    let v = v0(m, we, bt, p.c.mem, n);
    let b = bk0(t, f, m, we, w, bt, x, v);
    lemma_mac0(img, m, c, k, bt, t, f, i, stk, x, p.c.mem, n, w, ns, ms, p);
    lemma_mir0(img, m, c, k, bt, t, f, i, stk, x, zs, ps, w, ns, ms, st, p);
    lemma_begun0(img, m, c, k, bt, t, f, i, stk, x, p.c.mem, n, w, p.c.stk);
    assert(ends(t, we, w, cut, ns, seq![], ms, st, ids, os, b, v, p));
    thm_arrive(t, we, w, cut, ns, seq![], ms, st, ids, os, b, v, p);
}

/// The memories at the start.
#[verifier::spinoff_prover]
proof fn lemma_related0(img: Image, m: MirCrate, c: XEnv, k: KTab, bt: Boot, i: nat, stk: nat, ps: Seq<u64>, x: Start, n: nat)
    requires begin_ok(m, bt, i), known_ok(img, m, c, k, bt.recs), at_main(img, bt, stk, x), n == m.insts@[i as int].body->Some_0.locals@.len(), x.base == 0,
    ensures related(m, we0(img, m, c, k, bt, stk, x), bt, x, first_pt(m, fx0(c), bt, i, x, seat_at(m, c, i, ps, x.s.gpr[4])).c.mem, n),
{
    let (at, p) = (seat_at(m, c, i, ps, x.s.gpr[4]), first_pt(m, fx0(c), bt, i, x, seat_at(m, c, i, ps, x.s.gpr[4])));
    let (body, e, mem) = (m.insts@[i as int].body->Some_0, env_fx(fx0(c)), p.c.mem);
    thm_first_rel(img, m, c, k, bt, i, stk, ps, x);
    lemma_one_locs(p.c.stk[0]);
    assert(p.c.stk =~= seq![p.c.stk[0]]);
    assert(p.c.stk[0].locs =~= Seq::new(n, |j: int| first(m) + j as nat));
    lemma_seat0(m, bt, i, c, ps, x.s.gpr[4]);
    lemma_seats(m, bt, i, at);
    assert(BASE >= 0x1_0000_0000_0000) by (compute);
    lemma_first_lone(m, e, body, at, bt.recs as nat, x.s.gpr[6]);
    lemma_mem0(m, body, c, at, bt.recs as nat, x.s.gpr[6]);
    let kn = known_of(k, bt.recs);
    assert forall|j: nat, a: nat| #[trigger] kn.copy.contains((j, a)) implies j < mem.objs.len() && mem.objs[j as int].addr == (fx0(c).glob)(j) by {
        let q = choose|q: int| 0 <= q < k.copy@.len() && (#[trigger] k.copy@[q]).0 == j && k.copy@[q].1 == a;
        let gm = glob_mem(m, ev(c));
        let _ = k.copy@[q];
        assert(mem.objs[j as int] == gm.objs[j as int]);
        assert(gm.objs[j as int] == glob_obj(m, ev(c), j));
    }
}

// ---- the check ----

/// The entry's variables and nothing else.
fn vars_x() -> (r: (Arena, Vec<usize>))
    ensures r.0.wf(), r.0.ns@.len() == V_CUT, forall|k: int| 0 <= k < V_CUT ==> #[trigger] r.0.ns@[k] == Node::Var(k as usize), entry_ids(r.0.ns@, r.1@),
{
    let mut ns: Vec<Node> = Vec::new();
    let mut bs: Vec<usize> = Vec::new();
    while ns.len() < V_CUT
        invariant ns@.len() <= V_CUT, bs@.len() == ns@.len(), forall|k: int| 0 <= k < ns@.len() ==> #[trigger] ns@[k] == Node::Var(k as usize), forall|k: int| 0 <= k < ns@.len() ==> #[trigger] bs@[k] == k,
        decreases V_CUT - ns.len(),
    {
        let k = ns.len();
        ns.push(Node::Var(k));
        bs.push(k);
    }
    (Arena { ns }, bs)
}

/// The machine's state at the entry of `u`.
fn fresh_x(u: &Fun, a: &Arena) -> (m: MS)
    requires a.ns@.len() == V_CUT, forall|k: int| 0 <= k < V_CUT ==> #[trigger] a.ns@[k] == Node::Var(k as usize),
    ensures fresh(*u, a.ns@, m), ms_in(a.ns@, u.g.stk, m),
{
    let mut g: Vec<usize> = Vec::new();
    while g.len() < 16
        invariant g@.len() <= 16, forall|r: int| 0 <= r < g@.len() ==> #[trigger] g@[r] == reg0(r),
        decreases 16 - g.len(),
    {
        let r = g.len();
        g.push(if r == 4 { V_RSP } else { V_GPR + r });
    }
    MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: Vec::new(), pc: u.g.sym, log: Vec::new(), x: Vec::new(), hs: crate::tv_mx::holes_clone(&u.hs) }
}

/// MIR's state at the entry of `insts[i]`.
fn opened_x(i: usize, zs: &Vec<(usize, u64)>, ps: &Vec<u64>, a: &Arena) -> (st: SSt)
    requires zs@.len() == ps@.len(), a.ns@.len() == V_CUT,
    ensures opened(i as nat, zs@, ps@, st), st_in(a.ns@, st),
{
    let mut locs: Vec<LK> = Vec::new();
    let mut obs: Vec<Ob> = Vec::new();
    let mut j: usize = 0;
    while j < zs.len()
        invariant
            j <= zs@.len(), zs@.len() == ps@.len(), locs@.len() == j, obs@.len() == j, a.ns@.len() == V_CUT, forall|k: int| 0 <= k < j ==> #[trigger] locs@[k] == LK::Priv(k as usize),
            forall|k: int| 0 <= k < j ==> {
                let o = #[trigger] obs@[k];
                o.live && o.al == zs@[k].1 && o.pos == ps@[k] && o.cs@ == seq![if k == 1 || k == 2 { two(k) } else { Ck { n: zs@[k].0, k: CK::Un } }] && cks_in(a.ns@, o.cs@)
            },
        decreases zs@.len() - j,
    {
        let mut cs: Vec<Ck> = Vec::new();
        cs.push(if j == 1 { Ck { n: 8, k: CK::Word(V_GPR + 7) } } else if j == 2 { Ck { n: 8, k: CK::Int(V_GPR + 6) } } else { Ck { n: zs[j].0, k: CK::Un } });
        proof { assert(cs@ =~= seq![if j == 1 || j == 2 { two(j as int) } else { Ck { n: zs@[j as int].0, k: CK::Un } }]); }
        obs.push(Ob { cs, live: true, al: zs[j].1, pos: ps[j] });
        locs.push(LK::Priv(j));
        j += 1;
    }
    let mut frs: Vec<SFr> = Vec::new();
    frs.push(SFr { inst: i, bb: 0, locs, out: false, dest: None, next: None });
    SSt { frs, obs, log: Vec::new(), mark: (1, zs.len()), hint: Vec::new() }
}

/// **The check of the first pair**: `cut` is where `rt_start`, `insts[i]`, begins. `ids`, `os`: the cut's variables as registers' numbers in the entry's terms, and its private objects as locals.
pub fn first_x(c: &Dump, Ghost(t): Ghost<Tab>, u: &Fun, cut: &Stop, i: usize, ps: &Vec<u64>, ids: &Vec<usize>, os: &Vec<usize>) -> (r: bool)
    requires cx_ok(*c), cut.f < t.funs.len(), t.funs[cut.f as int] == *u,
    ensures r ==> opens_at(*c.m, t, *cut, i as nat, ps@),
{
    if i >= c.m.insts.len() || !plain_x(&cut.a) { return false; }
    let b = match &c.m.insts[i].body { Some(b) => b, None => return false };
    let zs = match sizes(c, b) { Some(x) => x, None => return false };
    if zs.len() != ps.len() { return false; }
    let (mut a, bs) = vars_x();
    if !ids_in_x(&a, ids) { return false; }
    let m = fresh_x(u, &a);
    let st = opened_x(i, &zs, ps, &a);
    let fs: Vec<Fact> = Vec::new();
    let ghost a0 = a;
    let r = joins_x(Ghost(t), u, cut, &bs, &mut a, &fs, Ghost(u.g.stk), &m, &st, ids, os);
    proof {
        if r {
            assert(fs@ =~= seq![]);
            assert(begins(*c.m, *u, i as nat, zs@, ps@, a0.ns@, m, st));
        }
    }
    r
}

/// The image has the code of every function.
fn codes_x(img: &Image, t: &Vec<Fun>) -> (r: bool)
    ensures r ==> forall|f: int| 0 <= f < t@.len() ==> #[trigger] holds(*img, t@[f].g.sym, t@[f].g.code@),
{
    let mut k: usize = 0;
    while k < t.len()
        invariant k <= t@.len(), forall|f: int| 0 <= f < k ==> #[trigger] holds(*img, t@[f].g.sym, t@[f].g.code@),
        decreases t@.len() - k,
    {
        if !holds_x(img, t[k].g.sym, &t[k].g.code) { return false; }
        k += 1;
    }
    true
}

/// `rt_start` has the entry `f`, and `stk` bytes are enough.
pub fn root_x(img: &Image, t: &Vec<Fun>, sites: Ghost<Seq<Site>>, bt: &Boot, f: usize, i: usize, stk: u64) -> (r: bool)
    ensures r ==> root_ok(Tab { funs: t@, sites: sites@ }, *bt, f as int, i as nat, stk as nat) && codes_in(*img, Tab { funs: t@, sites: sites@ }),
{
    if f >= t.len() { return false; }
    let u = &t[f];
    let r = u.inst == i && u.g.sym == bt.main && u.never && u.area.is_none() && crate::ef_enter::fun_ok_x(u) && argc_x(&u.g.gs) == 0 && stk % 8 == 0 && u.g.sym != OUT
        && u.need as u128 + u.rec as u128 * 126 <= stk as u128 && codes_x(img, t);
    proof {
        if r {
            assert(down(*u, 0) == u.need + u.rec * 126) by { assert(LEVELS - 1 - 0 == 126); }
            let tt = Tab { funs: t@, sites: sites@ };
            assert forall|f: int| 0 <= f < tt.funs.len() implies #[trigger] code_at(*img, tt, f) by { assert(holds(*img, t@[f].g.sym, t@[f].g.code@)); }
        }
    }
    r
}

} // verus!
