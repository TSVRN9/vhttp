//! **`memcpy`, `memmove` and `memset` in the walk over MIR and machine** (docs/x86/calls.md §2.4). LLVM calls them for a copy or a fill that MIR makes by itself, so MIR stays where it
//! is and the machine goes from the routine's address to its return address in one step, as after `ef_noop`. The bytes move as in the old walk's rule (`tv_memcall`): read as words, a
//! byte that nothing is known of as a new variable, and written at the destination, on the stack or as entries of the log. The length must be fixed by the facts, and for `memset` the
//! byte. The ranges must be the caller's to use: in a region of the image, in its own frame, or where a fact of the path (`Can`) lets it go. The code is read from the image.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::sysv_ret;
#[cfg(verus_keep_ghost)]
use crate::ef_alike::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_led::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Pt, Side};
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::{code_of, loaded};
use crate::mem::MemFn;
#[cfg(verus_keep_ghost)]
use crate::mem::{mem_byte, mem_code, mem_post, mem_pre};
#[cfg(verus_keep_ghost)]
use crate::mem_cpy::{lemma_cpy, top};
use crate::mem_img::{cpy_code_x, holds_x, set_code_x};
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, lemma_holds};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::mem_set::lemma_set;
use crate::state::*;
use crate::tv_area::*;
use crate::tv_call::*;
use crate::tv_cut::*;
use crate::tv_glue::Gl;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_memcall::*;
use crate::tv_mt::*;
use crate::tv_mx::*;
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
use vstd::prelude::*;

verus! {

/// The routine at `pc` in the image.
pub fn routine_at(img: &Image, pc: u64) -> (r: Option<MemFn>)
    ensures r matches Some(f) ==> !(f is Bcmp) && holds(*img, pc, mem_code(f)),
{
    let (cpy, set) = (cpy_code_x(), set_code_x());
    if holds_x(img, pc, &cpy) { Some(MemFn::Memcpy) } else if holds_x(img, pc, &set) { Some(MemFn::Memset) } else { None }
}

// ---- where the ranges are ----

/// In `s`, at a CALL's target, the `n` bytes at register `p` are mapped and do not wrap; if `x`, they are writable and not over the return address.
pub open spec fn open_to(s: MState, p: int, n: u64, x: bool) -> bool {
    &&& s.gpr[p] + n <= top() && mapped(s, s.gpr[p], n as nat)
    &&& x ==> writable(s, s.gpr[p], n as nat) && forall|k: int| 0 <= k < 8 ==> !crate::mem::within(#[trigger] wrap(s.gpr[4] + k) as int, s.gpr[p], n)
}

pub open spec fn reach_rg(stk: u64, gs: Seq<Rg>, ns: Seq<Node>, facts: Seq<Fact>, m: MS, off: u64, p: int, n: u64, x: bool) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(ns, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(ns, q, facts) && s.gpr[4] == lay.rsp - off ==> open_to(s, p, n, x)
}

/// Bytes that `may` allows are not those of the return address, which is in no hole.
proof fn lemma_may_open(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState, j: int, off: u64, p: int, n: u64, x: bool)
    requires
        rel(ns, q, lay, s0, m, stk, s), ms_in(ns, stk, m), 0 <= j < m.stk@.len(), m.stk@[j].off == off, m.stk@[j].n == 8, s.gpr[4] == lay.rsp - off, 0 <= p < 16,
        may_at(q.may, s.gpr[p], n, false), x ==> may_at(q.may, s.gpr[p], n, true),
    ensures open_to(s, p, n, x),
{
    let d = s.gpr[p];
    assert(may_ok(q.may, lay, s0));
    assert forall|k: int| 0 <= k < n implies s.mem.dom().contains(#[trigger] wrap(d + k)) && (x ==> s.wr.contains(wrap(d + k))) by {
        lemma_wrap_id((d + k) as u64);
        assert(q.may.contains(((d + k) as u64, false)));
        if x { assert(q.may.contains(((d + k) as u64, true))); }
    }
    if x {
        assert(slot_in(ns, stk, m.stk@[j]) && off_holes(m.hs@, off, 8));
        assert forall|k: int| 0 <= k < 8 implies !crate::mem::within(#[trigger] wrap(s.gpr[4] + k) as int, d, n) by {
            let a = (s.gpr[4] + k) as u64;
            lemma_wrap_id(a);
            if crate::mem::within(a as int, d, n) {
                assert(q.may.contains((a, false)));
                assert(own(lay, a));
                assert(in_hole(m.hs@, lay, a));
                let i = choose|i: int| 0 <= i < m.hs@.len() && lay.rsp - (#[trigger] m.hs@[i]).off <= a < lay.rsp - m.hs@[i].off + m.hs@[i].n;
                assert(off - 8 >= m.hs@[i].off || m.hs@[i].off - m.hs@[i].n >= off);
            }
        }
    }
}

/// `n` bytes at `at` are among those of a fact's permission.
pub open spec fn may_go(ns: Seq<Node>, facts: Seq<Fact>, at: usize, n: u64, w: bool) -> bool {
    forall|q: Rho, lay: Layout, s0: MState| #[trigger] pin(q, lay, s0) && facts_ok(ns, q, facts) ==> may_at(q.may, val(ns, q, at), n, false) && (w ==> may_at(q.may, val(ns, q, at), n, true))
}

proof fn lemma_may_part(q: Rho, lay: Layout, s0: MState, p: u64, z: u64, c: u64, n: u64, w: bool, w2: bool)
    requires pin(q, lay, s0), may_at(q.may, p, z, w2), w ==> w2, c + n <= z, n > 0,
    ensures wrap(p + c) == p + c, may_at(q.may, wrap(p + c), n, false), w ==> may_at(q.may, wrap(p + c), n, true),
{
    assert(may_ok(q.may, lay, s0));
    lemma_wrap_id((p + c) as u64);
    assert forall|b: u64| p <= b < p + z implies #[trigger] q.may.contains((b, false)) by { assert(q.may.contains((b, w2))); }
}

/// A fact of the path lets the run go there.
fn may_go_x(a: &Arena, fs: &Vec<Fact>, at: usize, n: u64, w: bool) -> (r: bool)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@),
    ensures r ==> may_go(a.ns@, fs@, at, n, w),
{
    if n == 0 { return false; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(at), facts_in(a.ns@, fs@), k <= fs@.len(), n > 0,
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if v == 1 {
            if let Node::Can(w2, p, l) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if w2 || !w {
                    if let (Some(z), Some(c)) = (as_const(a, l), crate::tv_ret::x_off(a, at, p)) {
                        if c <= z && n <= z - c {
                            proof {
                                assert forall|q: Rho, lay: Layout, s0: MState| #[trigger] pin(q, lay, s0) && facts_ok(a.ns@, q, fs@)
                                    implies may_at(q.may, val(a.ns@, q, at), n, false) && (w ==> may_at(q.may, val(a.ns@, q, at), n, true)) by {
                                    assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                    assert(val(a.ns@, q, l) == z);
                                    assert(may_at(q.may, val(a.ns@, q, p), z, w2));
                                    lemma_may_part(q, lay, s0, val(a.ns@, q, p), z, c, n, w, w2);
                                }
                            }
                            return true;
                        }
                    }
                }
            }
        }
        k += 1;
    }
    false
}

/// The `n` bytes at register `p` are the caller's to hand on.
fn reach_x(a: &Arena, stk: u64, gs: &Vec<Rg>, facts: &Vec<Fact>, m: &MS, off: u64, j: usize, p: usize, n: u64, x: bool) -> (r: bool)
    requires a.wf(), ms_in(a.ns@, stk, *m), facts_in(a.ns@, facts@), 8 <= off <= stk, j < m.stk@.len(), m.stk@[j as int].off == off, m.stk@[j as int].n == 8, p < 16,
    ensures r ==> reach_rg(stk, gs@, a.ns@, facts@, *m, off, p as int, n, x),
{
    hide(mrel);
    hide(placed);
    proof { assert(m.g@[p as int] < a.ns@.len()); }
    if let Some(pl) = place(gs, stk, off, a, m, &Rg { arg: 0, p, len: RLen::Fix(n), w: 1, x }) {
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a.ns@, q, facts@) && s.gpr[4] == lay.rsp - off
                implies open_to(s, p as int, n, x) by {
                lemma_avail(gs@, stk, off, a.ns@, *m, q, lay, s0, s, p, n, x, pl.x);
            }
        }
        return true;
    }
    if may_go_x(a, facts, m.g[p], n, x) {
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a.ns@, q, facts@) && s.gpr[4] == lay.rsp - off
                implies open_to(s, p as int, n, x) by {
                assert(pin(q, lay, s0) && s.gpr[p as int] == val(a.ns@, q, m.g@[p as int])) by { reveal(mrel); }
                lemma_may_open(a.ns@, q, lay, s0, *m, stk, s, j as int, off, p as int, n, x);
            }
        }
        return true;
    }
    false
}

// ---- the arguments ----

/// The arguments of `b.f` in the state `m`, and the return address.
pub open spec fn args_in(stk: u64, gs: Seq<Rg>, facts: Seq<Fact>, m: MS, b: MB) -> bool {
    let ns = b.a0.ns@;
    &&& !(b.f is Bcmp) && 8 <= b.off <= stk && b.n <= MAX_COPY && b.x < 0x100
    &&& crate::tv_memcall::down_by(ns, m.g@[4], b.off, stk) && 0 <= b.j < m.stk@.len() && m.stk@[b.j].off == b.off && m.stk@[b.j].n == 8
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, m.stk@[b.j].t) == wrap(q.vars[0] + b.ra)
    &&& forall|q: Rho| facts_ok(ns, q, facts) ==> #[trigger] val(ns, q, m.g@[2]) == b.n
    &&& b.f is Memset ==> forall|q: Rho| facts_ok(ns, q, facts) ==> #[trigger] val(ns, q, m.g@[6]) % 0x100 == b.x
    &&& reach_rg(stk, gs, ns, facts, m, b.off, 7, b.n, true)
    &&& !(b.f is Memset) ==> reach_rg(stk, gs, ns, facts, m, b.off, 6, b.n, false)
}

/// The registers at the routine's entry, and its precondition.
#[verifier::spinoff_prover]
proof fn lemma_args_in(stk: u64, gs: Seq<Rg>, facts: Seq<Fact>, m: MS, b: MB, q: Rho, lay: Layout, s0: MState, s: MState)
    requires args_in(stk, gs, facts, m, b), ms_in(b.a0.ns@, stk, m), rel(b.a0.ns@, q, lay, s0, m, stk, s), q.gs == gs, facts_ok(b.a0.ns@, q, facts),
    ensures
        mem_pre(b.f, s), s.gpr[4] == lay.rsp - b.off, stk <= lay.stk <= lay.rsp, s.gpr[2] == b.n, b.f is Memset ==> s.gpr[6] % 0x100 == b.x,
        le_bytes(s.mem, s.gpr[4], 8) == wrap(lay.base + b.ra),
{
    hide(rgs_ok);
    hide(le_bytes);
    hide(xms_ok);
    hide(fl_ok);
    hide(mem_now);
    hide(reach_rg);
    let ns = b.a0.ns@;
    assert(s.gpr[4] == val(ns, q, m.g@[4]) && s.gpr[2] == val(ns, q, m.g@[2]) && s.gpr[6] == val(ns, q, m.g@[6]) && s.gpr[7] == val(ns, q, m.g@[7]));
    assert(slot_in(ns, stk, m.stk@[b.j]));
    assert(open_to(s, 7, b.n, true)) by { reveal(reach_rg); }
    if !(b.f is Memset) { assert(open_to(s, 6, b.n, false)) by { reveal(reach_rg); } }
    assert(mapped(s, s.gpr[4], 8)) by {
        assert forall|k: int| 0 <= k < 8 implies s.mem.dom().contains(#[trigger] wrap(s.gpr[4] + k)) by {
            let a = (s.gpr[4] + k) as u64;
            lemma_wrap_id(a);
            assert(lay.rsp - lay.stk <= a < lay.rsp + 8);
            assert(s0.mem.dom().contains(a));
        }
    }
}

// ---- the routine's run ----

#[verifier::spinoff_prover]
pub proof fn lemma_go(img: Image, z: Fix, s: MState, f: MemFn) -> (r: (nat, MState, Seq<Leak>))
    requires
        holds(img, s.rip, mem_code(f)), !(f is Bcmp), loaded(img, 0, s), z.ctx.code == code_of(img, 0), mem_pre(f, s), s.gpr[4] <= z.rsp0, z.rsp0 + 8 <= u64::MAX,
    ensures goes(z, s, r.1, r.2, r.0), r.0 >= 1, state_ok(r.1), mem_post(f, s, r.1),
{
    hide(mem_code);
    hide(mem_pre);
    hide(mem_post);
    hide(loaded);
    hide(code_in);
    hide(holds);
    let y = Fix { sp: s.gpr[4], at: s.rip, bs: mem_code(f), ..z };
    lemma_wrap_id(s.rip);
    lemma_wrap_id((z.rsp0 + 8) as u64);
    lemma_holds(img, s.rip, y, 0, s);
    assert(state_ok(s)) by { reveal(mem_pre); }
    let ghost at = s.rip;
    let (k, r) = match f {
        MemFn::Memset => { assert(y.bs == crate::mem_code::set_code()) by { reveal(mem_code); } lemma_set(y, s) },
        _ => { assert(y.bs == crate::mem_code::cpy_code()) by { reveal(mem_code); } lemma_cpy(y, s, f) },
    };
    let tr = match f { MemFn::Memset => crate::mem_set::set_leak(at, s.gpr[4], s.gpr[7], s.gpr[2]), _ => crate::mem_cpy::cpy_leak(at, s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]) };
    lemma_goesa_at(y, s, r, tr, k, z.ret, z.rsp0);
    crate::tv_run::lemma_goes_at(Fix { ret: z.ret, rsp0: z.rsp0, ..y }, z, s, r, tr, k);
    (k, r, tr)
}

// ---- the state after it ----

/// The step: what `tv_memcall` makes of the arena and the state.
pub open spec fn copied(stk: u64, gs: Seq<Rg>, facts: Seq<Fact>, m: MS, b: MB) -> bool {
    &&& ext(b.a0, b.ar) && ext(b.ar, b.an) && ext(b.an, b.aw) && ext(b.aw, b.as_)
    &&& args_in(stk, gs, facts, m, b) && moved_by(stk, gs, facts, m, b)
    &&& ms_in(b.as_.ns@, stk, b.m2) && returned(b.aw.ns@, b.mw, b.as_.ns@, b.m2, b.off, b.ra, b.v, Some(m.g@[7]))
}

proof fn lemma_rel_same(ns: Seq<Node>, q: Rho, q2: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState)
    requires same(ns, q, q2), rel(ns, q, lay, s0, m, stk, s), q2.gs == q.gs,
    ensures rel(ns, q2, lay, s0, m, stk, s),
{
    hide(same);
    assert(rgs_ok(q2.gs, lay, s0));
    lemma_same_mrel(ns, q, q2, lay, s0, m, s);
}

/// The state with the bytes written is what `mw` says, and has the memory that the routine leaves.
#[verifier::spinoff_prover]
proof fn lemma_put_in(stk: u64, gs: Seq<Rg>, facts: Seq<Fact>, m: MS, b: MB, q: Rho, lay: Layout, s0: MState, s: MState, s2: MState) -> (sp: MState)
    requires
        copied(stk, gs, facts, m, b), facts_in(b.a0.ns@, facts), ms_in(b.a0.ns@, stk, m), rel(b.a0.ns@, q, lay, s0, m, stk, s), q.gs == gs, facts_ok(b.a0.ns@, q, facts), mem_post(b.f, s, s2),
    ensures ({
        let q2 = q_mem(q, b, s, s2);
        &&& rel(b.aw.ns@, q2, lay, s0, b.mw, stk, sp) && facts_ok(b.aw.ns@, q2, facts) && same(b.ar.ns@, q, q2) && sp == (MState { mem: sp.mem, ..s }) && sp.mem.dom() == s.mem.dom()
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
    hide(reach_rg);
    hide(returned);
    let q2 = q_mem(q, b, s, s2);
    let ws = Seq::new(b.n as nat, |i: int| src_byte(s.mem, s.gpr[6], i));
    lemma_args_in(stk, gs, facts, m, b, q, lay, s0, s);
    lemma_after_same(b.ar.ns@, q, b.v, s2, seq![], seq![], ws);
    crate::tv_step_base::lemma_rel_ext(b.a0, b.ar, stk, m);
    lemma_facts_ext(b.a0, b.ar, facts);
    lemma_rel_same(b.ar.ns@, q, q2, lay, s0, m, stk, s);
    lemma_same_facts(b.ar.ns@, q, q2, facts);
    crate::tv_step_base::lemma_rel_ext(b.ar, b.an, stk, m);
    lemma_facts_ext(b.ar, b.an, facts);
    let ns = b.an.ns@;
    assert(val(ns, q2, m.g@[7]) == s.gpr[7]) by { reveal(mrel); assert(m.g@[7] < ns.len()); }
    assert(val(b.a0.ns@, q, m.g@[6]) == s.gpr[6]) by { reveal(mrel); assert(m.g@[6] < b.a0.ns@.len()); }
    let sp = puts(ns, q2, s.gpr[7], b.ds, s);
    assert(rel(b.aw.ns@, q2, lay, s0, b.mw, stk, sp)) by { assert(rel(ns, q2, lay, s0, m, stk, s)); }
    let (src, p) = if b.f is Memset { (flat(b.x as u8), 0u64) } else { (s.mem, s.gpr[6]) };
    if !(b.f is Memset) {
        assert(has_bytes(q2, b.v + 16, s.mem, s.gpr[6], b.n as int)) by {
            assert forall|i: int| 0 <= i < b.n implies q2.vars[b.v + 16 + i] == (#[trigger] s.mem[wrap(s.gpr[6] + i)]) as u64 by { assert(ws[i] == src_byte(s.mem, s.gpr[6], i)); }
        }
        lemma_named(stk, gs, facts, b.a0, m, m.g@[6], b.ar, b.cs, (b.v + 16) as usize, b.an, b.ds, b.n as int, q, q2, lay, s0, s);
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

/// The state after a return with the memory of `sp`: the registers the caller may count on are `sp`'s.
#[verifier::spinoff_prover]
proof fn lemma_back_in(a: Arena, b: Arena, stk: u64, m: MS, m2: MS, off: u64, ra: u64, v: usize, t: usize, q: Rho, lay: Layout, s0: MState, sp: MState, s2: MState)
    requires
        ext(a, b), rel(a.ns@, q, lay, s0, m, stk, sp), ms_in(a.ns@, stk, m), ms_in(b.ns@, stk, m2), returned(a.ns@, m, b.ns@, m2, off, ra, v, Some(t)),
        t < a.ns@.len(), val(a.ns@, q, t) == s2.gpr[0], v <= usize::MAX - 16, q.vars.len() >= v + 16, forall|k: int| v <= k < v + 16 ==> #[trigger] q.vars[k] == s2.gpr[k - v],
        forall|c: u64| #[trigger] s2.mem[c] == sp.mem[c], s2.mem.dom() == sp.mem.dom(), s2.wr == sp.wr, state_ok(s2), sysv_ret(sp, s2),
    ensures mrel(b.ns@, q, lay, s0, m2, s2),
{
    hide(rgs_ok);
    hide(le_bytes);
    let (n0, n1) = (a.ns@, b.ns@);
    lemma_ext(a, b);
    lemma_lmem_ext(a, b, q, m.log@);
    assert(mem_now(n1, q, lay, s0, m2.log@, s2));
    assert forall|i: int| 0 <= i < 16 implies s2.gpr[i] == val(n1, q, #[trigger] m2.g@[i]) by {
        assert(m.g@[i] < n0.len() && sp.gpr[i] == val(n0, q, m.g@[i]));
        if i == 0 { lemma_ext_val(a, b, q, t); }
        else if volatile(i) { assert(n1[m2.g@[i] as int] == Node::Var((v + i) as usize)); assert(q.vars[v + i] == s2.gpr[i]); }
        else if i == 4 { assert(val(n1, q, m2.g@[4]) == wrap(val(n0, q, m.g@[4]) + 8)); }
        else { assert(m2.g@[i] == m.g@[i]); lemma_ext_val(a, b, q, m.g@[i]); }
    }
    assert(s2.mem =~= sp.mem);
    assert forall|i: int| 0 <= i < m2.stk@.len() implies le_bytes(s2.mem, (lay.rsp - (#[trigger] m2.stk@[i]).off) as u64, m2.stk@[i].n as nat) == val(n1, q, m2.stk@[i].t) by {
        let j = choose|j: int| 0 <= j < m.stk@.len() && #[trigger] m.stk@[j] == m2.stk@[i];
        assert(slot_in(n0, stk, m.stk@[j]));
        lemma_ext_val(a, b, q, m.stk@[j].t);
    }
}

/// The state at the return address.
#[verifier::spinoff_prover]
proof fn lemma_copied(stk: u64, gs: Seq<Rg>, facts: Seq<Fact>, m: MS, b: MB, q: Rho, lay: Layout, s0: MState, s: MState, s2: MState)
    requires
        copied(stk, gs, facts, m, b), facts_in(b.a0.ns@, facts), ms_in(b.a0.ns@, stk, m), rel(b.a0.ns@, q, lay, s0, m, stk, s), q.gs == gs, facts_ok(b.a0.ns@, q, facts),
        mem_post(b.f, s, s2), state_ok(s2),
    ensures ({
        let q2 = q_mem(q, b, s, s2);
        &&& same(b.ar.ns@, q, q2) && mrel(b.as_.ns@, q2, lay, s0, b.m2, s2) && s2.rip == wrap(lay.base + b.ra) && facts_ok(b.as_.ns@, q2, facts)
    }),
{
    hide(mrel);
    hide(same);
    hide(returned);
    hide(moved_by);
    hide(facts_ok);
    hide(reach_rg);
    let q2 = q_mem(q, b, s, s2);
    let sp = lemma_put_in(stk, gs, facts, m, b, q, lay, s0, s, s2);
    lemma_args_in(stk, gs, facts, m, b, q, lay, s0, s);
    lemma_facts_ext(b.a0, b.ar, facts);
    lemma_facts_ext(b.ar, b.an, facts);
    lemma_facts_ext(b.an, b.aw, facts);
    lemma_facts_ext(b.aw, b.as_, facts);
    let ws = Seq::new(b.n as nat, |i: int| src_byte(s.mem, s.gpr[6], i));
    assert(b.v <= usize::MAX - 16 && ms_in(b.aw.ns@, stk, b.mw) && b.mw.g@ == m.g@) by { reveal(moved_by); }
    assert(val(b.aw.ns@, q2, m.g@[7]) == s2.gpr[0]) by { reveal(mrel); assert(sp.gpr[7] == val(b.aw.ns@, q2, b.mw.g@[7])); }
    assert(m.g@[7] < b.aw.ns@.len()) by { assert(b.mw.g@[7] < b.aw.ns@.len()); }
    assert forall|k: int| b.v <= k < b.v + 16 implies #[trigger] q2.vars[k] == s2.gpr[k - b.v] by {}
    assert(sysv_ret(sp, s2)) by {
        assert(sp.mem =~= s2.mem);
        assert(s2.gpr[4] == wrap(s.gpr[4] + 8));
        lemma_ret_word(b.f, s, s2);
    }
    lemma_back_in(b.aw, b.as_, stk, b.mw, b.m2, b.off, b.ra, b.v, m.g@[7], q2, lay, s0, sp, s2);
}

/// The routine leaves the return address as it is.
proof fn lemma_ret_word(f: MemFn, s: MState, s2: MState)
    requires mem_pre(f, s), mem_post(f, s, s2), !(f is Bcmp),
    ensures le_bytes(s2.mem, s.gpr[4], 8) == le_bytes(s.mem, s.gpr[4], 8),
{
    hide(le_bytes);
    assert forall|k: int| 0 <= k < 8 implies s2.mem[#[trigger] wrap(s.gpr[4] + k)] == s.mem[wrap(s.gpr[4] + k)] by {
        assert(s2.mem[wrap(s.gpr[4] + k)] == mem_byte(f, s, wrap(s.gpr[4] + k)));
        assert(!crate::mem::within(wrap(s.gpr[4] + k) as int, s.gpr[7], s.gpr[2]));
    }
    lemma_le_same(s2.mem, s.mem, s.gpr[4], 8);
}

// ---- in the walk ----

/// MIR is where it was.
proof fn lemma_mir_on(stk: u64, gs: Seq<Rg>, f0: Seq<Fact>, m: MS, c: MB, st: SSt, b: Bk, q2: Rho, v: Vw, p: Pt, s2: MState)
    requires copied(stk, gs, f0, m, c), mir_ok(c.a0.ns@, st, b, v, p), st_in(c.a0.ns@, st), same(c.ar.ns@, b.q, q2), q2.gs == b.q.gs,
    ensures mir_ok(c.as_.ns@, st, turned(b, q2), v, Pt { s: s2, ..p }),
{
    hide(mir_ok);
    lemma_mir_ext(c.a0, c.ar, st, b, v, p);
    lemma_mir_same(c.ar.ns@, st, b, q2, v, p);
    lemma_ext_trans(c.ar, c.an, c.aw);
    lemma_ext_trans(c.ar, c.aw, c.as_);
    lemma_st_ext(c.a0, c.ar, cx_of(b, v), b.q, st, p.c);
    lemma_mir_ext(c.ar, c.as_, st, turned(b, q2), v, p);
    reveal(mir_ok);
}

/// One run through the step.
#[verifier::spinoff_prover]
proof fn lemma_copy(z: Wk, f: nat, w: Side, we: We, f0: Seq<Fact>, m: MS, c: MB, st: SSt, b: Bk, v: Vw, p: Pt) -> (r: (MState, Seq<Leak>, nat, Rho))
    requires
        run_of(z, w, we), begun(tab(z.t), we, f, b), mac_ok(w, gl(z, f), c.a0.ns@, m, b, p), mir_ok(c.a0.ns@, st, b, v, p), facts_ok(c.a0.ns@, b.q, f0),
        facts_in(c.a0.ns@, f0), ms_in(c.a0.ns@, gl(z, f).stk, m), st_in(c.a0.ns@, st), gl(z, f).up == 0, m.pc != OUT, c.m2.pc != OUT,
        holds(*z.img, m.pc, mem_code(c.f)), copied(gl(z, f).stk, gl(z, f).gs@, f0, m, c),
    ensures ({
        let (b2, p2) = (turned(b, r.3), Pt { s: r.0, ..p });
        &&& goes(b.z, p.s, r.0, r.1, r.2) && r.2 >= 1
        &&& begun(tab(z.t), we, f, b2) && mac_ok(w, gl(z, f), c.as_.ns@, c.m2, b2, p2) && mir_ok(c.as_.ns@, st, b2, v, p2) && facts_ok(c.as_.ns@, b2.q, f0)
    }),
{
    hide(mrel);
    hide(loaded);
    hide(mir_ok);
    let g = gl(z, f);
    let (s, lay) = (p.s, b.lay);
    lemma_at_dead(z, f, w, we, c.a0.ns@, m, b, p);
    assert(rel(c.a0.ns@, b.q, lay, b.s0, m, g.stk, s) && b.q.gs == g.gs@);
    lemma_args_in(g.stk, g.gs@, f0, m, c, b.q, lay, b.s0, s);
    assert(b.z.rsp0 + 8 <= u64::MAX) by { reveal(begun); }
    let (k, s2, tr) = lemma_go(*z.img, b.z, s, c.f);
    let q2 = q_mem(b.q, c, s, s2);
    lemma_copied(g.stk, g.gs@, f0, m, c, b.q, lay, b.s0, s, s2);
    let (b2, p2) = (turned(b, q2), Pt { s: s2, ..p });
    lemma_mir_on(g.stk, g.gs@, f0, m, c, st, b, q2, v, p, s2);
    assert(low_same(b.q.vars, q2.vars)) by { reveal(same); reveal(mrel); }
    lemma_begun_same(tab(z.t), we, f, b, q2);
    assert(b.z.ctx == b2.z.ctx);
    assert(lay.base == 0) by { reveal(begun); }
    (s2, tr, k, q2)
}

/// **The machine is at one of these routines, and goes on behind the call.**
#[verifier::spinoff_prover]
pub proof fn thm_led_copy(z: Wk, f: nat, f0: Seq<Fact>, m: MS, c: MB, st: SSt, h: Went)
    requires
        facts_in(c.a0.ns@, f0), st_in(c.a0.ns@, st), ms_in(c.a0.ns@, gl(z, f).stk, m), gl(z, f).up == 0, m.pc != OUT, c.m2.pc != OUT,
        holds(*z.img, m.pc, mem_code(c.f)), copied(gl(z, f).stk, gl(z, f).gs@, f0, m, c),
        led(z, f, c.as_.ns@, f0, c.m2, st, Went { mach: true, ..h }),
    ensures led(z, f, c.a0.ns@, f0, m, st, h),
{
    hide(copied);
    hide(holds);
    hide(mir_ok);
    hide(mac_ok);
    hide(facts_ok);
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), c.a0.ns@, f0, m, st, h) by {
        let (inv, hy, g, h1) = (inv_of(z.t, we, w), hy_of(z.t, we, f), gl(z, f), Went { mach: true, ..h });
        assert(runs(z, w, we, n));
        assert(seg(w, inv, hy, g, c.as_.ns@, f0, c.m2, st, h1));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, c.a0.ns@, m, b, p) && #[trigger] mir_ok(c.a0.ns@, st, b, v, p) && facts_ok(c.a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(begun(tab(z.t), we, f, b));
            let (s2, tr, k, q2) = lemma_copy(z, f, w, we, f0, m, c, st, b, v, p);
            let (b2, p2) = (turned(b, q2), Pt { s: s2, ..p });
            assert(hy(b2));
            assert(goal(w, inv, p2, h1));
            assert(crate::rt_more::same_run(w.z, b.z)) by { reveal(mac_ok); }
            crate::rt_more::lemma_leads_goes(w.z, b.z, p.s, p.k, s2, tr, k);
            lemma_mach_step(w, inv, p, s2, tr, k, h);
        }
    }
}

// ---- the check ----

pub open spec fn mb_in(f: MemFn, y: MA, a0: Arena) -> MB { MB { f, n: y.n, x: y.x, off: y.off, ra: y.ra, j: y.j as int, pd: y.pd, pq: y.pq, a0, ..arbitrary() } }

proof fn lemma_reach_back(a: Arena, b: Arena, stk: u64, gs: Seq<Rg>, facts: Seq<Fact>, m: MS, off: u64, p: int, n: u64, x: bool)
    requires reach_rg(stk, gs, b.ns@, facts, m, off, p, n, x), ext(a, b), ms_in(a.ns@, stk, m), facts_in(a.ns@, facts),
    ensures reach_rg(stk, gs, a.ns@, facts, m, off, p, n, x),
{
    hide(rel);
    hide(open_to);
    crate::tv_step_base::lemma_rel_ext(a, b, stk, m);
    lemma_facts_ext(a, b, facts);
}

/// The arguments.
#[verifier::spinoff_prover]
fn args_x(g: &Gl, a: &mut Arena, facts: &Vec<Fact>, m: &MS, f: MemFn) -> (r: Option<MA>)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, *m), facts_in(old(a).ns@, facts@), !(f is Bcmp),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> args_in(g.stk, g.gs@, facts@, *m, mb_in(f, y, *old(a))),
{
    hide(reach_rg);
    hide(facts_ok);
    let ghost a0 = *a;
    proof { assert(m.g@[2] < a.ns@.len() && m.g@[4] < a.ns@.len() && m.g@[6] < a.ns@.len()); lemma_ext(a0, a0); }
    let off = match rsp_down(a, m.g[4], g.stk) { Some(d) => d, None => return None };
    if off < 8 { return None; }
    let j = match slot_at(m, off, 8) { Some(j) => j, None => return None };
    proof { assert(slot_in(a.ns@, g.stk, m.stk@[j as int])); }
    let ra = match off_base(a, m.stk[j].t) { Some(c) => c, None => return None };
    let set = match f { MemFn::Memset => true, _ => false };
    let n = match fixed_at(a, facts, m.g[2]) { Some(n) => n, None => return None };
    let ghost a1 = *a;
    if n > MAX_COPY { return None; }
    proof { lemma_ms_ext(a0, a1, g.stk, *m); lemma_facts_ext(a0, a1, facts@); }
    if !reach_x(a, g.stk, &g.gs, facts, m, off, j, 7, n, true) { return None; }
    if !set && !reach_x(a, g.stk, &g.gs, facts, m, off, j, 6, n, false) { return None; }
    proof {
        lemma_reach_back(a0, a1, g.stk, g.gs@, facts@, *m, off, 7, n, true);
        if !set { lemma_reach_back(a0, a1, g.stk, g.gs@, facts@, *m, off, 6, n, false); }
    }
    let mut x: u64 = 0;
    if set {
        proof { assert(m.g@[6] < a.ns@.len()); }
        let t = low(a, 1, m.g[6]);
        let ghost a2 = *a;
        proof { lemma_facts_ext(a1, a2, facts@); lemma_ext_trans(a0, a1, a2); }
        x = match fixed_at(a, facts, t) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
        proof { lemma_ext_trans(a0, a2, *a); }
        if x >= 0x100 { return None; }
        proof {
            assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a0.ns@, q, m.g@[6]) % 0x100 == x by {
                lemma_facts_ext(a0, a1, facts@);
                lemma_ext_val(a0, a1, q, m.g@[6]);
                assert(facts_ok(a2.ns@, q, facts@));
                assert(val(a2.ns@, q, t) == x);
            }
        }
    }
    Some(MA { n, x, off, ra, j, pd: Place::Ro, pq: Place::Ro })
}

/// The machine behind the call.
#[verifier::spinoff_prover]
pub fn copy(img: &Image, g: &Gl, a: &mut Arena, facts: &Vec<Fact>, m: &MS) -> (r: Option<(MS, Ghost<MB>)>)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, *m), facts_in(old(a).ns@, facts@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((m2, b)) ==> b@.a0 == *old(a) && b@.as_ == *final(a) && b@.m2 == m2 && g.up == 0 && ms_in(final(a).ns@, g.stk, m2) && holds(*img, m.pc, mem_code(b@.f))
            && copied(g.stk, g.gs@, facts@, *m, b@),
{
    hide(args_in);
    hide(read_all);
    hide(ch_is);
    hide(named);
    hide(tiles);
    hide(all_known);
    hide(rel);
    hide(returned);
    hide(fresh);
    hide(holds);
    let ghost (a0, f0) = (*a, facts@);
    proof { lemma_ext_refl(*a); }
    if g.up != 0 { return None; }
    let f = match routine_at(img, m.pc) { Some(f) => f, None => return None };
    let y = match args_x(g, a, facts, m, f) { Some(y) => y, None => return None };
    let ghost b0 = mb_in(f, y, a0);
    let ghost a1 = *a;
    proof {
        lemma_ms_ext(a0, a1, g.stk, *m);
        lemma_facts_ext(a0, a1, f0);
        assert(y.off <= g.stk && y.n <= MAX_COPY && y.x < 0x100) by { reveal(args_in); }
    }
    let (v, cs, ds, ar) = match read_words(g.stk, &g.gs, a, facts, m, f, y.x, y.n) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost an = *a;
    proof {
        lemma_ext_trans(a0, a1, ar@);
        lemma_ext_trans(a0, ar@, an);
        lemma_ms_ext(a0, an, g.stk, *m);
        lemma_facts_ext(a0, an, f0);
        assert(m.g@[7] < an.ns@.len());
    }
    let mut mw = ms_clone(m, m.pc);
    proof { lemma_ms_view(an.ns@, g.stk, *m, mw); }
    let ghost mk = mw;
    if !write_all(a, g.stk, &g.gs, facts, &mut mw, m.g[7], &ds, Ghost(y.n as int)) { proof { lemma_ext_trans(a0, an, *a); } return None; }
    let ghost aw = *a;
    let d = m.g[7];
    proof { lemma_ext_trans(a0, an, aw); assert(d < a0.ns@.len()); }
    let m2 = state_x(a, g.stk, &mw, y.off, y.ra, v, Some(d));
    let ghost b = MB { v, cs: cs@, ds: ds@, ar: ar@, an, aw, mw, as_: *a, m2, ..b0 };
    proof {
        lemma_ext_trans(a0, aw, *a);
        assert(args_in(g.stk, g.gs@, f0, *m, b)) by { reveal(args_in); }
        assert(!(b.f is Bcmp));
        lemma_moved(g.stk, g.gs@, a0, a1, f0, *m, mk, b);
    }
    Some((m2, Ghost(b)))
}

} // verus!
