//! What the rows of the runtime's calls (`rt_glue`, `rt_glue6`, `rt_glue_main`) share: the code and the image's words a walk reads, the
//! symbolic state at a function's entry, and the leaks that depend on nothing but the load base and `rsp`.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::mem_img::holds_x;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, lemma_holds};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::state::*;
use crate::step::Env;
use crate::tv_glue::*;
use crate::tv_rom::roms;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{all_rom, grown, lemma_roms, segs_apart};
use crate::tv_step_ro::off_base;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

/// What the psABI gives at every function's entry (§3.2.1, §3.2.2): DF is clear, and the return address is at `rsp`, 8 below a multiple of 16.
pub open spec fn abi_in(s: MState) -> bool {
    state_ok(s) && !s.df && s.gpr[4] % 16 == 8 && s.gpr[4] + 8 <= u64::MAX && forall|a: u64| s.gpr[4] <= a < s.gpr[4] + 8 ==> #[trigger] s.mem.dom().contains(a)
}

/// `n` bytes of stack below `top`.
pub open spec fn room(s: MState, top: int, n: u64) -> bool {
    n <= top && forall|a: u64| top - n <= a < top ==> #[trigger] s.mem.dom().contains(a) && s.wr.contains(a)
}

/// `s` enters the function at `sym` of the image loaded as `lay` says.
pub open spec fn enters(img: Image, sym: u64, lay: Layout, s: MState) -> bool {
    loaded(img, lay.base, s) && s.rip == wrap(lay.base + sym) && lay.rsp == s.gpr[4] && lay.ret == le_bytes(s.mem, s.gpr[4], 8)
}

/// Its valuation; `more` are variables of the walk's own.
pub open spec fn vq(gs: Seq<Rg>, lay: Layout, s: MState, more: Seq<u64>) -> Rho {
    Rho { vars: seq![lay.base, lay.fs, lay.ret, lay.rsp] + s.gpr + Seq::new((V_CUT - V_ARG) as nat, |k: int| 0u64) + more, mem: s.mem, vals: seq![], gs, ..rho0() }
}

/// The register `i` of `g` is variable `reg_v(i)`: its value at entry, `rsp` as `lay` has it.
pub open spec fn reg_v(i: int) -> usize { if i == 4 { V_RSP } else { (V_GPR + i) as usize } }

pub open spec fn regs_in(ns: Seq<Node>, g: Seq<usize>) -> bool {
    g.len() == 16 && forall|i: int| 0 <= i < 16 ==> (#[trigger] g[i]) < ns.len() && ns[g[i] as int] == Node::Var(reg_v(i))
}

/// The state at entry.
pub open spec fn m_in(ns: Seq<Node>, m: MS, pc: u64) -> bool {
    regs_in(ns, m.g@) && m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && m.stk@.len() == 0 && m.log@.len() == 0 && m.x@.len() == 0 && m.pc == pc
}

pub fn regs_x(a: &mut Arena) -> (g: Vec<usize>)
    requires old(a).wf(),
    ensures final(a).wf(), ext(*old(a), *final(a)), regs_in(final(a).ns@, g@),
{
    let mut g: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < 16
        invariant k <= 16, g@.len() == k, a.wf(), ext(*old(a), *a), forall|i: int| 0 <= i < k ==> (#[trigger] g@[i]) < a.ns@.len() && a.ns@[g@[i] as int] == Node::Var(reg_v(i)),
        decreases 16 - k,
    {
        let ghost a1 = *a;
        let t = intern(a, Node::Var(if k == 4 { V_RSP } else { V_GPR + k }));
        proof {
            lemma_ext_trans(*old(a), a1, *a);
            assert forall|i: int| 0 <= i < k implies (#[trigger] g@[i]) < a.ns@.len() && a.ns@[g@[i] as int] == Node::Var(reg_v(i)) by { assert(a1.ns@[g@[i] as int] == a.ns@[g@[i] as int]); }
        }
        g.push(t);
        k += 1;
    }
    g
}

/// The arena and the state at the entry of `sym`.
pub fn enter_x(sym: u64) -> (r: (Arena, MS))
    ensures r.0.wf(), m_in(r.0.ns@, r.1, sym), ms_in(r.0.ns@, 0, r.1),
{
    let mut a = Arena { ns: Vec::new() };
    let g = regs_x(&mut a);
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: Vec::new(), pc: sym, log: Vec::new(), x: Vec::new(), hs: Vec::new() };
    (a, m)
}

/// The bytes of the image from `sym` on, `n` at most. Nothing is claimed of them: `holds_x` checks them.
fn bytes_at(img: &Image, sym: u64, n: usize) -> (r: Vec<u8>) {
    let mut v: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < img.segs.len()
        decreases img.segs@.len() - k,
    {
        let g = &img.segs[k];
        if g.x && g.vaddr <= sym && sym - g.vaddr < g.data.len() as u64 {
            let mut i: usize = (sym - g.vaddr) as usize;
            while i < g.data.len() && v.len() < n
                decreases g.data@.len() - i,
            {
                v.push(g.data[i]);
                i += 1;
            }
            return v;
        }
        k += 1;
    }
    v
}

pub const LOOK: usize = 256;

/// The code at `sym`, with the image's words it reads after the regions `gs`.
pub fn code_of_x(img: &Image, sym: u64, stk: u64, up: u64, gs: Vec<Rg>, stops: Vec<u64>) -> (r: Option<Gl>)
    requires segs_apart(*img),
    ensures r matches Some(g) ==> g.sym == sym && g.stk == stk && g.up == up && g.stops@ == stops@ && holds(*img, sym, g.code@) && grown(*img, gs@, g.gs@),
{
    let code = bytes_at(img, sym, LOOK);
    if code.len() == 0 || !holds_x(img, sym, code.as_slice()) { return None; }
    let mut gs = gs;
    roms(img, &code, sym, &mut gs);
    Some(Gl { code, sym, stk, up, gs, stops })
}

/// The run the walk is of.
pub open spec fn fix_of(img: Image, g: Gl, e: Env, lay: Layout, s: MState) -> Fix {
    Fix { ctx: ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: 0, at: s.rip, bs: g.code@ }
}

/// The same call with `stk` bytes of stack and no pointers of its own.
pub open spec fn lay_of(lay: Layout, stk: u64) -> Layout { Layout { stk, ptrs: seq![], args: seq![], ..lay } }

/// **At a function's entry** the walk's first state describes the machine.
#[verifier::spinoff_prover]
pub proof fn lemma_here(img: Image, g: Gl, e: Env, lay: Layout, s: MState, ns: Seq<Node>, m: MS)
    requires enters(img, g.sym, lay, s), abi_in(s), room(s, s.gpr[4] as int, g.stk), holds(img, g.sym, g.code@), g.up == 0, grown(img, seq![], g.gs@), m_in(ns, m, g.sym),
    ensures
        here(g, fix_of(img, g, e, lay, s), ns, vq(g.gs@, lay_of(lay, g.stk), s, seq![]), lay_of(lay, g.stk), s, seq![], m, seq![], s, s, 0),
        s.rip == lay.base + g.sym,
{
    hide(loaded);
    hide(holds);
    let z = fix_of(img, g, e, lay, s);
    let l2 = lay_of(lay, g.stk);
    let q = vq(g.gs@, l2, s, seq![]);
    lemma_holds(img, g.sym, z, lay.base, s);
    reveal(grown);
    assert(rgs_ok(seq![], l2, s));
    assert(g.gs@.take(0) =~= seq![]);
    lemma_roms(img, seq![], g.gs@, l2, s);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == s.gpr[i] by {}
    assert(pinv(q, l2, s));
    assert(writable(s, (l2.rsp - l2.stk) as u64, l2.stk as nat)) by {
        assert forall|k: int| 0 <= k < l2.stk implies s.wr.contains(#[trigger] wrap((l2.rsp - l2.stk) as u64 + k)) by {
            let b = (l2.rsp - l2.stk) as u64;
            let x = (b + k) as u64;
            assert(b == l2.rsp - l2.stk && wrap(b + k) == x);
            assert(s.gpr[4] as int - g.stk <= x < s.gpr[4] as int);
            assert(s.mem.dom().contains(x));
        }
    }
    assert(mem_rel(l2, s, s));
    assert(lmem(ns, q, m.log@) == s.mem);
    assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(ns, q, #[trigger] m.g@[i]) by { assert(ns[m.g@[i] as int] == Node::Var(reg_v(i))); assert(q.vars[V_GPR + i] == s.gpr[i]); }
    assert(mrel(ns, q, l2, s, m, s));
    lemma_goes_refl(z, s);
    assert(sl_vals(ns, q, seq![]) =~= seq![]);
}

// ---- reading a way's end ----

pub fn is_var(a: &Arena, t: usize, v: usize) -> (r: bool)
    ensures r ==> t < a.ns@.len() && a.ns@[t as int] == Node::Var(v),
{
    if t < a.ns.len() { match a.ns[t] { Node::Var(k) => k == v, _ => false } } else { false }
}

/// The term is the address of image offset `c`.
pub fn is_addr(img: &Image, a: &Arena, t: usize, c: u64) -> (r: bool)
    requires a.wf(),
    ensures r ==> t < a.ns@.len() && forall|q: Rho| q.vars.len() >= V_CUT && (img.fixed ==> q.vars[0] == 0) ==> #[trigger] val(a.ns@, q, t) == wrap(q.vars[0] + c),
{
    if t >= a.ns.len() { return false; }
    if img.fixed {
        if let Some(v) = as_const(a, t) { proof { lemma_node_const(*a, t, v); } return v == c; }
    }
    match off_base(a, t) { Some(v) => v == c, None => false }
}

/// The callee-saved registers have their values at entry.
pub open spec fn kept(ns: Seq<Node>, g: Seq<usize>) -> bool {
    forall|i: int| i == 3 || i == 5 || 12 <= i < 16 ==> (#[trigger] g[i]) < ns.len() && ns[g[i] as int] == Node::Var(reg_v(i))
}

pub fn kept_x(a: &Arena, m: &MS) -> (r: bool)
    requires m.g@.len() == 16,
    ensures r ==> kept(a.ns@, m.g@),
{
    is_var(a, m.g[3], V_GPR + 3) && is_var(a, m.g[5], V_GPR + 5) && is_var(a, m.g[12], V_GPR + 12) && is_var(a, m.g[13], V_GPR + 13)
        && is_var(a, m.g[14], V_GPR + 14) && is_var(a, m.g[15], V_GPR + 15)
}

// ---- leaks that say nothing ----

/// `t` depends on the load base and `rsp` alone.
pub open spec fn plain_t(ns: Seq<Node>, t: usize) -> bool { forall|q: Rho, q2: Rho| alike(q, q2) ==> #[trigger] val(ns, q, t) == #[trigger] val(ns, q2, t) }

pub open spec fn alike(q: Rho, q2: Rho) -> bool { q.vars.len() >= V_CUT && q2.vars.len() >= V_CUT && q.vars[0] == q2.vars[0] && q.vars[3] == q2.vars[3] }

/// The valuation of the leaks: all of `lay` and the entry state that they may depend on.
pub open spec fn lq(base: u64, rsp: u64) -> Rho { Rho { vars: Seq::new(V_CUT as nat, |i: int| if i == 0 { base } else if i == 3 { rsp } else { 0 }), ..rho0() } }

pub fn plain_x(a: &Arena, t: usize, fuel: u8) -> (r: bool)
    requires a.wf(),
    ensures r ==> t < a.ns@.len() && plain_t(a.ns@, t),
    decreases fuel,
{
    if fuel == 0 || t >= a.ns.len() { return false; }
    match a.ns[t] {
        Node::Var(k) => k == V_BASE || k == V_RSP,
        Node::Const(_) => true,
        Node::Bin(op, x, y) => {
            let r = plain_x(a, x, fuel - 1) && plain_x(a, y, fuel - 1);
            proof {
                if r {
                    assert forall|q: Rho, q2: Rho| alike(q, q2) implies #[trigger] val(a.ns@, q, t) == #[trigger] val(a.ns@, q2, t) by {
                        assert(node_ok(a.ns@[t as int], t as int));
                        assert(val(a.ns@, q, x) == val(a.ns@, q2, x) && val(a.ns@, q, y) == val(a.ns@, q2, y));
                    }
                }
            }
            r
        },
        Node::Low(n, x) => {
            let r = plain_x(a, x, fuel - 1);
            proof {
                if r {
                    assert forall|q: Rho, q2: Rho| alike(q, q2) implies #[trigger] val(a.ns@, q, t) == #[trigger] val(a.ns@, q2, t) by {
                        assert(node_ok(a.ns@[t as int], t as int));
                        assert(val(a.ns@, q, x) == val(a.ns@, q2, x));
                    }
                }
            }
            r
        },
        Node::Load(_, _) | Node::Can(_, _, _) | Node::Live(_, _) => false,
    }
}

/// So do the leaks `ls`: they are what `lq` says.
pub open spec fn plain_ls(ns: Seq<Node>, ls: Seq<SL>) -> bool {
    forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] sl_vals(ns, q, ls) == sl_vals(ns, lq(q.vars[0], q.vars[3]), ls)
}

fn plain_ids(a: &Arena, v: &Vec<usize>) -> (r: bool)
    requires a.wf(),
    ensures r ==> forall|i: int| 0 <= i < v@.len() ==> plain_t(a.ns@, #[trigger] v@[i]),
{
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), a.wf(), forall|i: int| 0 <= i < k ==> plain_t(a.ns@, #[trigger] v@[i]),
        decreases v@.len() - k,
    {
        if !plain_x(a, v[k], 32) { return false; }
        k += 1;
    }
    true
}

pub open spec fn plain_l(ns: Seq<Node>, l: SL) -> bool {
    match l { SL::Pc(_) => true, SL::Rd(a, _) | SL::Wr(a, _) => plain_t(ns, a), SL::Vt(v) => forall|i: int| 0 <= i < v@.len() ==> plain_t(ns, #[trigger] v@[i]) }
}

pub fn plain_ls_x(a: &Arena, ls: &Vec<SL>) -> (r: bool)
    requires a.wf(),
    ensures r ==> plain_ls(a.ns@, ls@),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), a.wf(), forall|i: int| 0 <= i < k ==> plain_l(a.ns@, #[trigger] ls@[i]),
        decreases ls@.len() - k,
    {
        let ok = match &ls[k] { SL::Pc(_) => true, SL::Rd(t, _) | SL::Wr(t, _) => plain_x(a, *t, 32), SL::Vt(v) => plain_ids(a, v) };
        if !ok { return false; }
        k += 1;
    }
    proof {
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] sl_vals(a.ns@, q, ls@) == sl_vals(a.ns@, lq(q.vars[0], q.vars[3]), ls@) by {
            let p = lq(q.vars[0], q.vars[3]);
            assert(alike(q, p));
            assert forall|i: int| 0 <= i < ls@.len() implies sl_val(a.ns@, q, ls@[i]) == sl_val(a.ns@, p, ls@[i]) by {
                assert(plain_l(a.ns@, ls@[i]));
                if let SL::Vt(v) = ls@[i] {
                    assert forall|j: int| 0 <= j < v@.len() implies val(a.ns@, q, v@[j]) == val(a.ns@, p, v@[j]) by { assert(plain_t(a.ns@, v@[j])); }
                    assert(sl_val(a.ns@, q, ls@[i])->Vt_0 =~= sl_val(a.ns@, p, ls@[i])->Vt_0);
                }
            }
            assert(sl_vals(a.ns@, q, ls@) =~= sl_vals(a.ns@, p, ls@));
        }
    }
    true
}

} // verus!
