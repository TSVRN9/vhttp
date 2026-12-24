//! Calls of `memcpy`, `memmove` and `memset` (docs/x86/calls.md §3), which LLVM writes for a copy or a fill of MIR: MIR has no call there, so the MIR path
//! stays where it is and the machine goes from the routine's address to the return address in one step. The length must be a constant, and for
//! `memset` the byte too; both ranges must lie where the caller may read and write. The bytes come by `tv_words`: read as a list of words, those
//! that nothing is known of as variables of their own, and written at the destination.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::mem::{MemFn, MemTab};
#[cfg(verus_keep_ghost)]
use crate::mem::{mem_byte, mem_code, mem_in, mem_leak, mem_post, mem_pre, mem_sym};
#[cfg(verus_keep_ghost)]
use crate::mem_cpy::{lemma_cpy, top};
#[cfg(verus_keep_ghost)]
use crate::mem_img::lemma_holds;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::mem_set::lemma_set;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::state::{Leak, MState};
use crate::tv_area::*;
use crate::tv_call::*;
use crate::tv_cut::*;
use crate::tv_leak::*;
use crate::tv_mt::*;
use crate::tv_mx::*;
use crate::tv_run::*;
#[cfg(verus_keep_ghost)]
use crate::tv_same::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_base::rel;
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::lemma_wrap_id;
use crate::tv_step_ro::off_base;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_words::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame};
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
use vstd::prelude::*;

verus! {

/// The longest copy the rule takes; every 8 bytes are a term, and every byte that nothing is known of is one.
pub const MAX_COPY: u64 = 0x1000;

/// The routine at `pc`, but for `bcmp`.
pub fn routine(t: &MemTab, pc: u64) -> (r: Option<MemFn>)
    ensures r matches Some(f) ==> !(f is Bcmp) && mem_sym(*t, f) == pc,
{
    if pc == t.memcpy { Some(MemFn::Memcpy) } else if pc == t.memmove { Some(MemFn::Memmove) } else if pc == t.memset { Some(MemFn::Memset) } else { None }
}

// ---- where the ranges are ----

/// The range of `n` bytes at register `p`, as a region of a callee.
pub open spec fn span_rg(p: usize, n: u64, x: bool) -> Rg { Rg { arg: 0, p, len: RLen::Fix(n), w: 1, x } }

/// A range the caller may hand on is mapped and does not wrap; one to write is writable and not over the return address.
#[verifier::spinoff_prover]
pub proof fn lemma_avail(hs: Seq<Rg>, stk: u64, off: u64, ns: Seq<Node>, m: MS, q: Rho, lay: Layout, s0: MState, s: MState, p: usize, n: u64, x: bool, pl: Place)
    requires
        rel(ns, q, lay, s0, m, stk, s), q.gs == hs, 8 <= off <= stk, p < 16, placed(hs, stk, off, ns, m, span_rg(p, n, x), pl), s.gpr[4] == lay.rsp - off,
    ensures
        s.gpr[p as int] + n <= top(), mapped(s, s.gpr[p as int], n as nat),
        x ==> writable(s, s.gpr[p as int], n as nat) && forall|k: int| 0 <= k < 8 ==> !crate::mem::within(#[trigger] wrap(s.gpr[4] + k) as int, s.gpr[p as int], n),
{
    let g = span_rg(p, n, x);
    let d = s.gpr[p as int];
    assert(lies(hs, stk, off, g, pl, lay, s0, s));
    assert(span(g, s) == n) by (nonlinear_arith) requires span(g, s) == n * 1;
    assert forall|a: u64| #[trigger] within(g, s, a) implies s.mem.dom().contains(a) && (x ==> s.wr.contains(a) && !(lay.rsp - off <= a < lay.rsp - off + 8)) by {
        if own(lay, a) {
            let o = a - (lay.rsp - lay.stk);
            lemma_wrap_id(a);
            assert(wrap((lay.rsp - lay.stk) as u64 + o) == a);
            assert(s0.wr.contains(wrap((lay.rsp - lay.stk) as u64 + o)));
        }
        match pl {
            Place::In { h, .. } => { assert(rg_ok(q.gs[h as int], lay, s0)); assert(rg_has(hs[h as int], s0, a)); },
            Place::Own { .. } => { assert(own(lay, a)); },
            Place::Ro => { assert(ro_at(s0, a)); },
        }
    }
    assert forall|k: int| 0 <= k < n implies s.mem.dom().contains(#[trigger] wrap(d + k)) && (x ==> s.wr.contains(wrap(d + k))) by {
        lemma_wrap_id((d + k) as u64);
        assert(within(g, s, (d + k) as u64));
    }
    if x {
        assert forall|k: int| 0 <= k < 8 implies !crate::mem::within(#[trigger] wrap(s.gpr[4] + k) as int, d, n) by {
            let a = (s.gpr[4] + k) as u64;
            lemma_wrap_id(a);
            if crate::mem::within(a as int, d, n) { assert(within(g, s, a)); }
        }
    }
}

// ---- the routine's run ----

/// The run of `f` from its first instruction, for every return point at or above the caller's `rsp` at entry.
#[verifier::spinoff_prover]
proof fn lemma_mem_go(cx: Cx, ns: Seq<Node>, facts: Seq<Fact>, m: MS, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, f: MemFn, off: u64) -> (r: (nat, MState))
    requires
        cx_ok(cx), at(cx, ns, facts, m, q, z, lay, s0, s), m.pc == mem_sym(*cx.mt, f), !(f is Bcmp), mem_pre(f, s), s.gpr[4] == lay.rsp - off, 8 <= off <= lay.rsp,
    ensures
        gos(z, s, r.1, mem_leak(f, wrap(lay.base + m.pc), s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]), r.0), state_ok(r.1), mem_post(f, s, r.1),
{
    hide(mem_code);
    hide(mem_leak);
    hide(mem_pre);
    hide(mem_post);
    hide(loaded);
    hide(code_in);
    hide(crate::mem_img::holds);
    hide(rgs_ok);
    let img = cx.gh@.img;
    let at = wrap(lay.base + m.pc);
    let y = Fix { ctx: z.ctx, e: z.e, ret: z.ret, rsp0: z.rsp0, sp: s.gpr[4], at, bs: mem_code(f) };
    assert(crate::mem_img::holds(img, m.pc, mem_code(f))) by { reveal(mem_in); assert(mem_in(img, *cx.mt)); let _ = mem_sym(*cx.mt, f); }
    lemma_holds(img, m.pc, y, lay.base, s0);
    lemma_code(cx.gs@, q.may, y, lay, s0, s);
    assert(away(y)) by { lemma_wrap_id((lay.rsp + 8) as u64); }
    let (k, r) = match f {
        MemFn::Memset => { assert(y.bs == crate::mem_code::set_code() && mem_leak(f, at, s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]) == crate::mem_set::set_leak(at, s.gpr[4], s.gpr[7], s.gpr[2])) by { reveal(mem_code); reveal(mem_leak); } lemma_set(y, s) },
        _ => { assert(y.bs == crate::mem_code::cpy_code() && mem_leak(f, at, s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]) == crate::mem_cpy::cpy_leak(at, s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2])) by { reveal(mem_code); reveal(mem_leak); } lemma_cpy(y, s, f) },
    };
    let tr = mem_leak(f, at, s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]);
    assert forall|ret: u64, sp: u64| z.rsp0 <= sp && sp + 8 <= u64::MAX implies #[trigger] goes(Fix { ret, rsp0: sp, ..z }, s, r, tr, k) by {
        lemma_wrap_id((sp + 8) as u64);
        lemma_goesa_at(y, s, r, tr, k, ret, sp);
        lemma_goes_at(Fix { ret, rsp0: sp, ..y }, Fix { ret, rsp0: sp, ..z }, s, r, tr, k);
    }
    (k, r)
}

// ---- the rule ----

/// What the rule built. `a0`: the arena at the start; `ar`: with the words `cs` read; `an`: with the names of the unknown bytes, the variables from `v + 16`
/// on; `aw`: with the state `mw` that has them written; `as_`: with the state `m2` after the return.
pub ghost struct MB {
    pub f: MemFn, pub n: u64, pub x: u64, pub off: u64, pub ra: u64, pub j: int, pub pd: Place, pub pq: Place, pub v: usize, pub cs: Seq<Ch>, pub ds: Seq<Ch>,
    pub a0: Arena, pub ar: Arena, pub an: Arena, pub aw: Arena, pub mw: MS, pub as_: Arena, pub m2: MS,
}

/// The arguments, where they are, and the return address.
pub open spec fn args_at(cx: Cx, facts: Seq<Fact>, m: MS, b: MB) -> bool {
    let ns = b.a0.ns@;
    &&& !(b.f is Bcmp) && m.pc == mem_sym(*cx.mt, b.f) && 8 <= b.off <= cx.stk && b.n <= MAX_COPY && b.x < 0x100
    &&& down_by(ns, m.g@[4], b.off, cx.stk) && 0 <= b.j < m.stk@.len() && m.stk@[b.j].off == b.off && m.stk@[b.j].n == 8
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, m.stk@[b.j].t) == wrap(q.vars[0] + b.ra)
    &&& forall|q: Rho| facts_ok(ns, q, facts) ==> #[trigger] val(ns, q, m.g@[2]) == b.n
    &&& b.f is Memset ==> forall|q: Rho| facts_ok(ns, q, facts) ==> #[trigger] val(ns, q, m.g@[6]) % 0x100 == b.x
    &&& placed(cx.gs@, cx.stk, b.off, ns, m, span_rg(7, b.n, true), b.pd)
    &&& !(b.f is Memset) ==> placed(cx.gs@, cx.stk, b.off, ns, m, span_rg(6, b.n, false), b.pq)
}

pub open spec fn down_by(ns: Seq<Node>, t: usize, off: u64, stk: u64) -> bool { forall|q: Rho| q.vars.len() >= V_CUT && q.vars[3] >= stk ==> #[trigger] val(ns, q, t) == q.vars[3] - off }

/// The words, read and written.
pub open spec fn moved_by(stk: u64, gs: Seq<Rg>, facts: Seq<Fact>, m: MS, b: MB) -> bool {
    &&& tiles(b.ds, b.n as int) && fresh(b.ar.ns@, b.v) && b.v + 16 + b.n <= usize::MAX && all_known(b.an.ns@, b.ds)
    &&& if b.f is Memset { forall|q: Rho, i: int| 0 <= i < b.ds.len() ==> #[trigger] ch_is(b.an.ns@, q, flat(b.x as u8), 0, b.ds[i]) } else {
        tiles(b.cs, b.n as int) && read_all(stk, gs, facts, b.a0.ns@, m, m.g@[6], b.ar.ns@, b.cs) && named(b.cs, (b.v + 16) as usize, b.an.ns@, b.ds)
    }
    &&& ms_in(b.aw.ns@, stk, b.mw) && b.mw.g@ == m.g@ && b.mw.pc == m.pc
    &&& forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(b.an.ns@, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(b.an.ns@, q, facts)
        ==> rel(b.aw.ns@, q, lay, s0, b.mw, stk, puts(b.an.ns@, q, val(b.an.ns@, q, m.g@[7]), b.ds, s))
}

/// The state after the return is right.
pub open spec fn mem_did(cx: Cx, facts: Seq<Fact>, m: MS, b: MB) -> bool {
    &&& ext(b.a0, b.ar) && ext(b.ar, b.an) && ext(b.an, b.aw) && ext(b.aw, b.as_)
    &&& args_at(cx, facts, m, b) && moved_by(cx.stk, cx.gs@, facts, m, b)
    &&& ms_in(b.as_.ns@, cx.stk, b.m2) && returned(b.aw.ns@, b.mw, b.as_.ns@, b.m2, b.off, b.ra, b.v, Some(m.g@[7]))
}

/// And so is the rest `w` of the run, over the arena `ae`.
pub open spec fn mem_built(cx: Cx, cuts: Seq<Cut>, facts: Seq<Fact>, m: MS, l: ML, b: MB, ae: Arena, w: PT, c: MC) -> bool {
    &&& cx_ok(cx) && facts_in(b.a0.ns@, facts) && ms_in(b.a0.ns@, cx.stk, m) && ml_in(b.a0.ns@, l) && mem_did(cx, facts, m, b) && ext(b.as_, ae)
    &&& mx_right(cx, cuts, b.as_.ns@, facts, b.m2, l, ae.ns@, w)
    &&& c.f == b.f && c.at == m.pc && c.ids@ == seq![m.g@[4], m.g@[7], m.g@[if b.f is Memset { 7int } else { 6 }], m.g@[2]]
}

/// The registers at the routine's entry, and its precondition.
#[verifier::spinoff_prover]
proof fn lemma_args(cx: Cx, facts: Seq<Fact>, m: MS, b: MB, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState)
    requires args_at(cx, facts, m, b), ms_in(b.a0.ns@, cx.stk, m), at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s),
    ensures
        rel(b.a0.ns@, q, lay, s0, m, cx.stk, s), mem_pre(b.f, s), s.gpr[4] == lay.rsp - b.off, cx.stk <= lay.stk <= lay.rsp, s.gpr[2] == b.n, b.f is Memset ==> s.gpr[6] % 0x100 == b.x,
        le_bytes(s.mem, s.gpr[4], 8) == wrap(lay.base + b.ra), q.gs == cx.gs@,
{
    hide(rgs_ok);
    hide(le_bytes);
    hide(placed);
    hide(xms_ok);
    hide(fl_ok);
    hide(mem_now);
    let ns = b.a0.ns@;
    assert(s.gpr[4] == val(ns, q, m.g@[4]) && s.gpr[2] == val(ns, q, m.g@[2]) && s.gpr[6] == val(ns, q, m.g@[6]) && s.gpr[7] == val(ns, q, m.g@[7]));
    assert(slot_in(ns, cx.stk, m.stk@[b.j]));
    lemma_avail(cx.gs@, cx.stk, b.off, ns, m, q, lay, s0, s, 7, b.n, true, b.pd);
    if !(b.f is Memset) { lemma_avail(cx.gs@, cx.stk, b.off, ns, m, q, lay, s0, s, 6, b.n, false, b.pq); }
    assert(mapped(s, s.gpr[4], 8)) by {
        assert forall|k: int| 0 <= k < 8 implies s.mem.dom().contains(#[trigger] wrap(s.gpr[4] + k)) by {
            let a = (s.gpr[4] + k) as u64;
            lemma_wrap_id(a);
            assert(lay.rsp - lay.stk <= a < lay.rsp + 8);
            assert(s0.mem.dom().contains(a));
        }
    }
}

/// `q` with what the routine left: its registers, and the bytes it read.
pub open spec fn q_mem(q: Rho, b: MB, s: MState, s2: MState) -> Rho { q_after(q, b.v, s2, seq![], seq![], Seq::new(b.n as nat, |i: int| src_byte(s.mem, s.gpr[6], i))) }

/// The state of the CALL with the bytes written is what `mw` says, and has the memory the routine leaves.
#[verifier::spinoff_prover]
proof fn lemma_mem_put(cx: Cx, facts: Seq<Fact>, m: MS, b: MB, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, s2: MState) -> (sp: MState)
    requires
        args_at(cx, facts, m, b), moved_by(cx.stk, cx.gs@, facts, m, b), ext(b.a0, b.ar), ext(b.ar, b.an), ext(b.an, b.aw), facts_in(b.a0.ns@, facts), ms_in(b.a0.ns@, cx.stk, m),
        at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), mem_post(b.f, s, s2),
    ensures ({
        let q2 = q_mem(q, b, s, s2);
        &&& at(cx, b.aw.ns@, facts, b.mw, q2, z, lay, s0, sp) && same(b.ar.ns@, q, q2) && sp == (MState { mem: sp.mem, ..s }) && sp.mem.dom() == s.mem.dom()
        &&& forall|c: u64| #[trigger] s2.mem[c] == sp.mem[c]
    }),
{
    hide(mrel);
    hide(same);
    hide(le_bytes);
    hide(rgs_ok);
    hide(read_all);
    hide(named);
    hide(tiles);
    hide(ch_is);
    hide(placed);
    let q2 = q_mem(q, b, s, s2);
    let ws = Seq::new(b.n as nat, |i: int| src_byte(s.mem, s.gpr[6], i));
    lemma_args(cx, facts, m, b, q, z, lay, s0, s);
    lemma_after_same(b.ar.ns@, q, b.v, s2, seq![], seq![], ws);
    lemma_at_ext(cx, b.a0, b.ar, facts, m, q, z, lay, s0, s);
    lemma_ms_ext(b.a0, b.ar, cx.stk, m);
    lemma_facts_ext(b.a0, b.ar, facts);
    lemma_same_at(cx, b.ar, facts, m, q, q2, z, lay, s0, s);
    lemma_at_ext(cx, b.ar, b.an, facts, m, q2, z, lay, s0, s);
    lemma_ms_ext(b.ar, b.an, cx.stk, m);
    lemma_facts_ext(b.ar, b.an, facts);
    let ns = b.an.ns@;
    assert(val(ns, q2, m.g@[7]) == s.gpr[7]) by { reveal(mrel); assert(m.g@[7] < ns.len()); }
    assert(val(b.a0.ns@, q, m.g@[6]) == s.gpr[6]) by { reveal(mrel); assert(m.g@[6] < b.a0.ns@.len()); }
    let sp = puts(ns, q2, s.gpr[7], b.ds, s);
    assert(rel(b.aw.ns@, q2, lay, s0, b.mw, cx.stk, sp)) by { assert(rel(ns, q2, lay, s0, m, cx.stk, s)); }
    let (src, p) = if b.f is Memset { (flat(b.x as u8), 0u64) } else { (s.mem, s.gpr[6]) };
    if !(b.f is Memset) {
        assert(has_bytes(q2, b.v + 16, s.mem, s.gpr[6], b.n as int)) by {
            assert forall|i: int| 0 <= i < b.n implies q2.vars[b.v + 16 + i] == (#[trigger] s.mem[wrap(s.gpr[6] + i)]) as u64 by { assert(ws[i] == src_byte(s.mem, s.gpr[6], i)); }
        }
        lemma_named(cx.stk, cx.gs@, facts, b.a0, m, m.g@[6], b.ar, b.cs, (b.v + 16) as usize, b.an, b.ds, b.n as int, q, q2, lay, s0, s);
    }
    assert(s.gpr[7] + b.n <= top() && (!(b.f is Memset) ==> s.gpr[6] + b.n <= top()));
    lemma_puts(ns, q2, s.gpr[7], b.ds, s, src, p, b.n as int);
    lemma_facts_ext(b.an, b.aw, facts);
    assert(sp.mem.dom() == s.mem.dom()) by { reveal(mrel); }
    assert forall|c: u64| #[trigger] s2.mem[c] == sp.mem[c] by {
        assert(s2.mem[c] == mem_byte(b.f, s, c));
        if s.gpr[7] <= c < s.gpr[7] + b.n && b.f is Memset { assert(src[(p + (c - s.gpr[7])) as u64] == b.x as u8); }
    }
    sp
}

/// What the MIR run has still to do is the same under a valuation that says the same.
proof fn lemma_left_same(cx: Cx, a: Arena, q: Rho, q2: Rho, l: ML, r: Rem)
    requires left_l(cx, a.ns@, q, l, r), same(a.ns@, q, q2),
    ensures left_l(cx, a.ns@, q2, l, r),
{
    hide(same);
    match l {
        ML::Ret(g) | ML::At(_, g) => crate::tv_same::lemma_same_frame(a.ns@, q, q2, g),
        ML::Call(c) => { lemma_same_kvs(*cx.x.m, a.ns@, q, q2, c.ks@); crate::tv_same::lemma_same_frame(a.ns@, q, q2, c.cf); },
        ML::Dead => {},
    }
}

/// The state at the return.
#[verifier::spinoff_prover]
proof fn lemma_mem_back(cx: Cx, facts: Seq<Fact>, m: MS, b: MB, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, s2: MState)
    requires
        args_at(cx, facts, m, b), moved_by(cx.stk, cx.gs@, facts, m, b), ext(b.a0, b.ar), ext(b.ar, b.an), ext(b.an, b.aw), ext(b.aw, b.as_), facts_in(b.a0.ns@, facts), ms_in(b.a0.ns@, cx.stk, m),
        ms_in(b.as_.ns@, cx.stk, b.m2), returned(b.aw.ns@, b.mw, b.as_.ns@, b.m2, b.off, b.ra, b.v, Some(m.g@[7])),
        at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), mem_post(b.f, s, s2), state_ok(s2),
    ensures same(b.ar.ns@, q, q_mem(q, b, s, s2)), at(cx, b.as_.ns@, facts, b.m2, q_mem(q, b, s, s2), z, lay, s0, s2),
{
    hide(mrel);
    hide(same);
    hide(returned);
    hide(fixed);
    hide(moved_by);
    hide(facts_ok);
    let q2 = q_mem(q, b, s, s2);
    let sp = lemma_mem_put(cx, facts, m, b, q, z, lay, s0, s, s2);
    lemma_args(cx, facts, m, b, q, z, lay, s0, s);
    lemma_facts_ext(b.a0, b.ar, facts);
    lemma_facts_ext(b.ar, b.an, facts);
    lemma_facts_ext(b.an, b.aw, facts);
    let ws = Seq::new(b.n as nat, |i: int| src_byte(s.mem, s.gpr[6], i));
    assert(b.v <= usize::MAX - 16 && ms_in(b.aw.ns@, cx.stk, b.mw) && b.mw.g@ == m.g@) by { reveal(moved_by); }
    assert(val(b.aw.ns@, q2, m.g@[7]) == s2.gpr[0]) by { reveal(mrel); assert(sp.gpr[7] == val(b.aw.ns@, q2, b.mw.g@[7])); }
    assert(m.g@[7] < b.aw.ns@.len()) by { assert(b.mw.g@[7] < b.aw.ns@.len()); }
    assert forall|k: int| b.v <= k < b.v + 16 implies #[trigger] q2.vars[k] == s2.gpr[k - b.v] by {}
    lemma_back_core(cx, b.aw, b.as_, facts, b.mw, b.m2, b.off, b.ra, b.v, Some(m.g@[7]), q2, z, lay, s0, s, sp, s2);
}

/// The routine's arguments are the terms of the node.
#[verifier::spinoff_prover]
proof fn lemma_ids(cx: Cx, facts: Seq<Fact>, m: MS, b: MB, ae: Arena, c: MC, q: Rho, q3: Rho, z: Fix, lay: Layout, s0: MState, s: MState)
    requires
        ext(b.a0, ae), ms_in(b.a0.ns@, cx.stk, m), at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), same(b.a0.ns@, q, q3), c.f == b.f, !(b.f is Bcmp),
        c.ids@ == seq![m.g@[4], m.g@[7], m.g@[if b.f is Memset { 7int } else { 6 }], m.g@[2]],
    ensures mem_leak(b.f, wrap(lay.base + c.at), s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]) == mem_ls(c.f, wrap(q3.vars[0] + c.at), valn(ae.ns@, q3, c.ids@)),
{
    hide(same);
    hide(fixed);
    hide(facts_ok);
    hide(pin);
    hide(mem_rel);
    hide(mem_now);
    hide(xms_ok);
    hide(fl_ok);
    assert forall|i: int| 0 <= i < 16 implies val(ae.ns@, q3, #[trigger] m.g@[i]) == s.gpr[i] by {
        assert(m.g@[i] < b.a0.ns@.len());
        lemma_ext_val(b.a0, ae, q3, m.g@[i]);
        lemma_same_val(b.a0.ns@, q, q3, m.g@[i]);
    }
    let xs = valn(ae.ns@, q3, c.ids@);
    assert(xs.len() == 4 && s.gpr[4] == xs[0] && s.gpr[7] == xs[1] && (!(b.f is Memset) ==> s.gpr[6] == xs[2]) && s.gpr[2] == xs[3]);
    assert(q3.vars[0] == lay.base) by { reveal(same); reveal(pin); }
    reveal(mem_ls);
}

/// The run of the routine, and where it leaves the machine and the MIR path.
#[verifier::spinoff_prover]
proof fn lemma_mem_mid(cx: Cx, facts: Seq<Fact>, m: MS, l: ML, b: MB, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem) -> (o: (nat, MState, Rho))
    requires
        cx_ok(cx), facts_in(b.a0.ns@, facts), ms_in(b.a0.ns@, cx.stk, m), ml_in(b.a0.ns@, l), mem_did(cx, facts, m, b),
        at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), left_l(cx, b.a0.ns@, q, l, r),
    ensures
        gos(z, s, o.1, mem_leak(b.f, wrap(lay.base + m.pc), s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]), o.0),
        same(b.a0.ns@, q, o.2), at(cx, b.as_.ns@, facts, b.m2, o.2, z, lay, s0, o.1), left_l(cx, b.as_.ns@, o.2, l, r),
{
    hide(at);
    hide(left_l);
    hide(same);
    hide(moved_by);
    hide(args_at);
    hide(returned);
    hide(gos);
    hide(cx_ok);
    hide(mem_leak);
    hide(mem_pre);
    hide(mem_post);
    assert(!(b.f is Bcmp) && m.pc == mem_sym(*cx.mt, b.f) && 8 <= b.off <= cx.stk) by { reveal(args_at); }
    lemma_args(cx, facts, m, b, q, z, lay, s0, s);
    let (k, s2) = lemma_mem_go(cx, b.a0.ns@, facts, m, q, z, lay, s0, s, b.f, b.off);
    let q2 = q_mem(q, b, s, s2);
    lemma_mem_back(cx, facts, m, b, q, z, lay, s0, s, s2);
    lemma_ext_trans(b.ar, b.an, b.aw);
    lemma_ext_trans(b.ar, b.aw, b.as_);
    lemma_left_l_ext(cx, b.a0, b.ar, q, l, r);
    lemma_left_same(cx, b.ar, q, q2, l, r);
    lemma_left_l_ext(cx, b.ar, b.as_, q2, l, r);
    lemma_same_refl(b.a0.ns@, q);
    lemma_same_trans(b.a0, b.ar, q, q, q2);
    (k, s2, q2)
}

/// One run through the rule.
#[verifier::spinoff_prover]
proof fn lemma_mem_path(cx: Cx, cuts: Seq<Cut>, facts: Seq<Fact>, m: MS, l: ML, b: MB, ae: Arena, w: Box<PT>, c: MC, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem)
    requires mem_built(cx, cuts, facts, m, l, b, ae, *w, c), at(cx, b.a0.ns@, facts, m, q, z, lay, s0, s), left_l(cx, b.a0.ns@, q, l, r),
    ensures good(cx, cuts, b.a0.ns@, q, ae.ns@, z, lay, s0, s, r, PT::Mem(c, w)),
{
    hide(at);
    hide(left_l);
    hide(same);
    hide(moved_by);
    hide(args_at);
    hide(returned);
    hide(ends);
    hide(gos);
    hide(cx_ok);
    hide(mem_leak);
    let (k, s2, q2) = lemma_mem_mid(cx, facts, m, l, b, q, z, lay, s0, s, r);
    assert(good(cx, cuts, b.as_.ns@, q2, ae.ns@, z, lay, s0, s2, r, *w));
    let q3 = choose|q3: Rho| #[trigger] same(b.as_.ns@, q2, q3) && ends(cx, cuts, ae.ns@, q3, z, lay, s0, s2, r, *w);
    lemma_ext_trans(b.a0, b.ar, b.an);
    lemma_ext_trans(b.a0, b.an, b.aw);
    lemma_ext_trans(b.a0, b.aw, b.as_);
    lemma_ext_trans(b.a0, b.as_, ae);
    lemma_same_trans(b.a0, b.as_, q, q2, q3);
    assert(!(b.f is Bcmp)) by { reveal(args_at); }
    lemma_ids(cx, facts, m, b, ae, c, q, q3, z, lay, s0, s);
    lemma_ends_mem(cx, cuts, ae.ns@, q3, z, lay, s0, s, s2, k, r, c, w);
}

/// The value of `t` under the facts, if they fix it.
pub fn fixed_at(a: &mut Arena, facts: &Vec<Fact>, t: usize) -> (r: Option<u64>)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(c) ==> forall|q: Rho| facts_ok(old(a).ns@, q, facts@) ==> #[trigger] val(old(a).ns@, q, t) == c,
{
    let ghost a0 = *a;
    let u = simp(a, facts, t, 8);
    let r = as_const(a, u);
    proof { if let Some(c) = r { assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a0.ns@, q, t) == c by { assert(val(a.ns@, q, u) == c); } } }
    r
}

/// The words of the copy or the fill, all known: read, then named from the variable `v + 16` on.
#[verifier::spinoff_prover]
pub fn read_words(stk: u64, gs: &Vec<Rg>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, f: MemFn, x: u64, n: u64) -> (r: Option<(usize, Ghost<Seq<Ch>>, Vec<Ch>, Ghost<Arena>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, facts@), x < 0x100, n <= MAX_COPY,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((v, cs, ds, ar)) ==> {
            &&& ext(*old(a), ar@) && ext(ar@, *final(a)) && tiles(ds@, n as int) && fresh(ar@.ns@, v) && v + 16 + n <= usize::MAX && all_known(final(a).ns@, ds@)
            &&& if f is Memset { forall|q: Rho, i: int| 0 <= i < ds@.len() ==> #[trigger] ch_is(final(a).ns@, q, flat(x as u8), 0, ds@[i]) } else {
                tiles(cs@, n as int) && read_all(stk, gs@, facts@, old(a).ns@, *m, m.g@[6], ar@.ns@, cs@) && named(cs@, (v + 16) as usize, final(a).ns@, ds@)
            }
        },
{
    hide(read_all);
    hide(ch_is);
    hide(fresh);
    let ghost a0 = *a;
    let set = match f { MemFn::Memset => true, _ => false };
    if set {
        let ds = fills(a, x, n);
        let v = match fresh_var(a) { Some(v) => v, None => return None };
        if v > usize::MAX - 0x2000 { return None; }
        proof { lemma_ext(*a, *a); }
        return Some((v, Ghost(ds@), ds, Ghost(*a)));
    }
    proof { assert(m.g@[6] < a.ns@.len()); }
    let cs = words(a, stk, gs, facts, m, m.g[6], n);
    let ghost ar = *a;
    let v = match fresh_var(a) { Some(v) => v, None => return None };
    if v > usize::MAX - 0x2000 { return None; }
    let ds = name(a, &cs, v + 16, Ghost(n as int));
    proof {
        lemma_ext_trans(a0, ar, *a);
        assert(all_known(a.ns@, ds@)) by {
            reveal(read_all);
            assert forall|i: int| 0 <= i < ds@.len() implies ((#[trigger] ds@[i]).t matches Some(t) && t < a.ns@.len()) by { assert(ds@[i].o == cs@[i].o); }
        }
    }
    Some((v, Ghost(cs@), ds, Ghost(ar)))
}

/// Where the call is: the routine's arguments and the return address.
pub struct MA { pub n: u64, pub x: u64, pub off: u64, pub ra: u64, pub j: usize, pub pd: Place, pub pq: Place }

pub open spec fn mb_of(f: MemFn, y: MA, a0: Arena) -> MB { MB { f, n: y.n, x: y.x, off: y.off, ra: y.ra, j: y.j as int, pd: y.pd, pq: y.pq, a0, ..arbitrary() } }

#[verifier::spinoff_prover]
fn args(cx: &Cx, a: &mut Arena, facts: &Vec<Fact>, m: &MS, f: MemFn) -> (r: Option<MA>)
    requires old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), facts_in(old(a).ns@, facts@), !(f is Bcmp), m.pc == mem_sym(*cx.mt, f),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> args_at(*cx, facts@, *m, mb_of(f, y, *old(a))),
{
    hide(placed);
    hide(facts_ok);
    let ghost a0 = *a;
    proof { assert(m.g@[2] < a.ns@.len() && m.g@[4] < a.ns@.len() && m.g@[6] < a.ns@.len()); lemma_ext(a0, a0); }
    let off = match rsp_down(a, m.g[4], cx.stk) { Some(d) => d, None => return None };
    if off < 8 { return None; }
    let j = match slot_at(m, off, 8) { Some(j) => j, None => return None };
    proof { assert(slot_in(a.ns@, cx.stk, m.stk@[j as int])); }
    let ra = match off_base(a, m.stk[j].t) { Some(c) => c, None => return None };
    let set = match f { MemFn::Memset => true, _ => false };
    let n = match fixed_at(a, facts, m.g[2]) { Some(n) => n, None => return None };
    let ghost a1 = *a;
    if n > MAX_COPY { return None; }
    proof { lemma_ms_ext(a0, a1, cx.stk, *m); lemma_facts_ext(a0, a1, facts@); }
    let pd = match place(&cx.gs, cx.stk, off, a, m, &Rg { arg: 0, p: 7, len: RLen::Fix(n), w: 1, x: true }) { Some(p) => p.x, None => return None };
    let mut x: u64 = 0;
    let mut pq = Place::Ro;
    if set {
        proof { assert(m.g@[6] < a.ns@.len()); }
        let t = low(a, 1, m.g[6]);
        let ghost a2 = *a;
        proof { lemma_facts_ext(a1, a2, facts@); lemma_ext_trans(a0, a1, a2); }
        x = match fixed_at(a, facts, t) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
        if x >= 0x100 { proof { lemma_ext_trans(a0, a2, *a); } return None; }
        proof {
            lemma_ext_trans(a0, a2, *a);
            assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a0.ns@, q, m.g@[6]) % 0x100 == x by {
                lemma_facts_ext(a0, a1, facts@);
                lemma_ext_val(a0, a1, q, m.g@[6]);
                assert(facts_ok(a2.ns@, q, facts@));
                assert(val(a2.ns@, q, t) == x);
            }
        }
    } else {
        pq = match place(&cx.gs, cx.stk, off, a, m, &Rg { arg: 0, p: 6, len: RLen::Fix(n), w: 1, x: false }) { Some(p) => p.x, None => return None };
    }
    proof {
        lemma_one_back(cx.gs@, cx.stk, off, a0, a1, *m, span_rg(7, n, true), pd);
        if !set { lemma_one_back(cx.gs@, cx.stk, off, a0, a1, *m, span_rg(6, n, false), pq); }
    }
    Some(MA { n, x, off, ra, j, pd, pq })
}

pub proof fn lemma_one_back(hs: Seq<Rg>, stk: u64, off: u64, a: Arena, b: Arena, m: MS, g: Rg, x: Place)
    requires placed(hs, stk, off, b.ns@, m, g, x), ext(a, b), ms_in(a.ns@, stk, m),
    ensures placed(hs, stk, off, a.ns@, m, g, x),
{
    hide(mrel);
    hide(lies);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == hs && #[trigger] mrel(a.ns@, q, lay, s0, m, s) implies lies(hs, stk, off, g, x, lay, s0, s) by {
        lemma_mrel_ext(a, b, stk, m, q, lay, s0, s);
    }
}

/// The machine after the routine.
#[verifier::spinoff_prover]
pub fn after_mem(cx: &Cx, a: &mut Arena, facts: &Vec<Fact>, m: &MS, f: MemFn) -> (r: Option<(MS, Ghost<MB>)>)
    requires cx_ok(*cx), old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), facts_in(old(a).ns@, facts@), !(f is Bcmp), m.pc == mem_sym(*cx.mt, f),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((m2, b)) ==> b@.a0 == *old(a) && b@.as_ == *final(a) && b@.m2 == m2 && b@.f == f && mem_did(*cx, facts@, *m, b@) && ms_in(final(a).ns@, cx.stk, m2),
{
    hide(cx_ok);
    hide(args_at);
    hide(read_all);
    hide(ch_is);
    hide(named);
    hide(tiles);
    hide(all_known);
    hide(rel);
    hide(returned);
    hide(fresh);
    let ghost (a0, f0) = (*a, facts@);
    let y = match args(cx, a, facts, m, f) { Some(y) => y, None => return None };
    let ghost b0 = mb_of(f, y, a0);
    let ghost a1 = *a;
    proof {
        lemma_ms_ext(a0, a1, cx.stk, *m);
        lemma_facts_ext(a0, a1, f0);
        assert(y.off <= cx.stk && y.n <= MAX_COPY && y.x < 0x100) by { reveal(args_at); }
    }
    let (v, cs, ds, ar) = match read_words(cx.stk, &cx.gs, a, facts, m, f, y.x, y.n) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost an = *a;
    proof {
        lemma_ext_trans(a0, a1, ar@);
        lemma_ext_trans(a0, ar@, an);
        lemma_ms_ext(a0, an, cx.stk, *m);
        lemma_facts_ext(a0, an, f0);
        assert(m.g@[7] < an.ns@.len());
    }
    let mut mw = ms_clone(m, m.pc);
    proof { lemma_ms_view(an.ns@, cx.stk, *m, mw); }
    let ghost mk = mw;
    if !write_all(a, cx.stk, &cx.gs, facts, &mut mw, m.g[7], &ds, Ghost(y.n as int)) { proof { lemma_ext_trans(a0, an, *a); } return None; }
    let ghost aw = *a;
    let d = m.g[7];
    proof { lemma_ext_trans(a0, an, aw); assert(d < a0.ns@.len()); }
    let m2 = state_x(a, cx.stk, &mw, y.off, y.ra, v, Some(d));
    let ghost b = MB { v, cs: cs@, ds: ds@, ar: ar@, an, aw, mw, as_: *a, m2, ..b0 };
    proof {
        lemma_ext_trans(a0, aw, *a);
        assert(args_at(*cx, f0, *m, b)) by { reveal(args_at); }
        lemma_moved(cx.stk, cx.gs@, a0, a1, f0, *m, mk, b);
    }
    Some((m2, Ghost(b)))
}

/// `moved_by`, from what the parts give: the words are read at `a1`, and `mk`, the state they are written from, is `m`.
#[verifier::spinoff_prover]
pub proof fn lemma_moved(stk: u64, gs: Seq<Rg>, a0: Arena, a1: Arena, facts: Seq<Fact>, m: MS, mk: MS, b: MB)
    requires
        b.a0 == a0, ext(a0, a1), ms_in(a0.ns@, stk, m), facts_in(a0.ns@, facts), tiles(b.ds, b.n as int), fresh(b.ar.ns@, b.v), b.v + 16 + b.n <= usize::MAX, all_known(b.an.ns@, b.ds),
        if b.f is Memset { forall|q: Rho, i: int| 0 <= i < b.ds.len() ==> #[trigger] ch_is(b.an.ns@, q, flat(b.x as u8), 0, b.ds[i]) } else {
            tiles(b.cs, b.n as int) && read_all(stk, gs, facts, a1.ns@, m, m.g@[6], b.ar.ns@, b.cs) && named(b.cs, (b.v + 16) as usize, b.an.ns@, b.ds)
        },
        ms_in(b.aw.ns@, stk, b.mw), b.mw.g@ == m.g@, b.mw.pc == m.pc,
        mk.g@ == m.g@, mk.fl == m.fl, mk.stk@ == m.stk@, mk.log@ == m.log@, mk.x@ == m.x@, mk.hs@ == m.hs@,
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(b.an.ns@, q, lay, s0, mk, stk, s) && q.gs == gs && facts_ok(b.an.ns@, q, facts)
            ==> rel(b.aw.ns@, q, lay, s0, b.mw, stk, puts(b.an.ns@, q, val(b.an.ns@, q, m.g@[7]), b.ds, s)),
    ensures moved_by(stk, gs, facts, m, b),
{
    hide(mrel);
    hide(ch_is);
    hide(tiles);
    hide(named);
    hide(facts_ok);
    hide(fresh);
    assert(m.g@[6] < a0.ns@.len());
    lemma_ms_view(b.an.ns@, stk, m, mk);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(b.an.ns@, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(b.an.ns@, q, facts)
        implies rel(b.aw.ns@, q, lay, s0, b.mw, stk, puts(b.an.ns@, q, val(b.an.ns@, q, m.g@[7]), b.ds, s)) by {
        let _ = mrel(b.an.ns@, q, lay, s0, mk, s);
        assert(rel(b.an.ns@, q, lay, s0, mk, stk, s));
    }
    if !(b.f is Memset) { lemma_read_back(stk, gs, facts, a0, a1, m, m.g@[6], b.ar.ns@, b.cs); }
}

/// Words read in a longer arena are those of the shorter.
proof fn lemma_read_back(stk: u64, gs: Seq<Rg>, fs: Seq<Fact>, a: Arena, b: Arena, m: MS, p: usize, n1: Seq<Node>, cs: Seq<Ch>)
    requires read_all(stk, gs, fs, b.ns@, m, p, n1, cs), ext(a, b), ms_in(a.ns@, stk, m), facts_in(a.ns@, fs), p < a.ns@.len(),
    ensures read_all(stk, gs, fs, a.ns@, m, p, n1, cs),
{
    hide(rel);
    hide(ch_is);
    crate::tv_step_base::lemma_rel_ext(a, b, stk, m);
    assert forall|i: int| 0 <= i < cs.len() implies (match (#[trigger] cs[i]).t { None => cs[i].n == 1, Some(t) => t < n1.len() })
        && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a.ns@, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(a.ns@, q, fs) && cs[i].t is Some ==> ch_is(n1, q, s.mem, val(a.ns@, q, p), cs[i]) by {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a.ns@, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(a.ns@, q, fs) && cs[i].t is Some implies ch_is(n1, q, s.mem, val(a.ns@, q, p), cs[i]) by {
            assert(rel(b.ns@, q, lay, s0, m, stk, s));
            lemma_facts_ext(a, b, fs);
            lemma_ext_val(a, b, q, p);
        }
    }
}

/// **The rule** for the routine `f`, whose address the machine is at.
#[verifier::spinoff_prover]
pub fn mx_mem(cx: &Cx, cuts: &Vec<Cut>, a: &mut Arena, facts: &mut Vec<Fact>, m: &MS, l: &ML, f: MemFn, fuel: u64) -> (r: Option<PT>)
    requires
        cx_ok(*cx), old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), ml_in(old(a).ns@, *l), facts_in(old(a).ns@, old(facts)@), cuts_in(cuts@, cx.stk),
        !(f is Bcmp), m.pc == mem_sym(*cx.mt, f),
    ensures
        r matches Some(w) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && pt_in(final(a).ns@, w) && final(facts)@ == old(facts)@
            &&& mx_right(*cx, cuts@, old(a).ns@, old(facts)@, *m, *l, final(a).ns@, w)
        },
    decreases fuel, 1int, MT::End(ML::Dead),
{
    hide(cx_ok);
    hide(mem_did);
    hide(left_l);
    hide(at);
    hide(good);
    let ghost (a0, f0) = (*a, facts@);
    let (m2, b) = match after_mem(cx, a, facts, m, f) { Some(x) => x, None => return None };
    let ghost as_ = *a;
    proof { lemma_facts_ext(a0, as_, f0); lemma_left_l_ext(*cx, a0, as_, rho0(), *l, arbitrary()); }
    let w = match mx(cx, cuts, a, facts, m2, l, fuel) { Some(w) => w, None => return None };
    let w = Box::new(w);
    proof { lemma_ext_trans(a0, as_, *a); assert(m.g@[4] < a0.ns@.len() && m.g@[7] < a0.ns@.len() && m.g@[6] < a0.ns@.len() && m.g@[2] < a0.ns@.len()); }
    let mut ids: Vec<usize> = Vec::new();
    ids.push(m.g[4]);
    ids.push(m.g[7]);
    ids.push(match f { MemFn::Memset => m.g[7], _ => m.g[6] });
    ids.push(m.g[2]);
    let c = MC { f, at: m.pc, ids };
    proof {
        assert(ids@ =~= seq![m.g@[4], m.g@[7], m.g@[if f is Memset { 7int } else { 6 }], m.g@[2]]);
        assert(pt_in(a.ns@, PT::Mem(c, w)));
        assert(mem_built(*cx, cuts@, f0, *m, *l, b@, *a, *w, c));
        assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(*cx, a0.ns@, f0, *m, q, z, lay, s0, s) && #[trigger] left_l(*cx, a0.ns@, q, *l, r)
            implies good(*cx, cuts@, a0.ns@, q, a.ns@, z, lay, s0, s, r, PT::Mem(c, w)) by {
            lemma_mem_path(*cx, cuts@, f0, *m, *l, b@, *a, w, c, q, z, lay, s0, s, r);
        }
    }
    Some(PT::Mem(c, w))
}

} // verus!
