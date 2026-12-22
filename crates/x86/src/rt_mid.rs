//! **Walks from the middle of a function** (docs/x86/runtime.md §6), for compiled code that calls the runtime's assembly and goes on after it: at the start,
//! and again at each return from a call, `rsp` is `depth` below the entry's and some words of the frame are known (`seated`); a walk of `tv_glue` goes on from
//! there to the next call or the return, and `Want` says what its registers and frame must be then.
use crate::abi::Layout;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, lemma_holds};
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::rt_glue::{at_v, holds_g};
use crate::rt_glue_at::*;
#[cfg(verus_keep_ghost)]
use crate::rt_glue_end::lemma_still_loaded;
#[cfg(verus_keep_ghost)]
use crate::rt_more::{leads, lemma_leads_goes, lemma_leads_trans};
use crate::state::*;
use crate::tv_glue::*;
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{grown, lemma_roms, segs_apart};
use crate::tv_step_opnd::{resolve, FUEL};
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

// ---- where a walk begins ----

/// The machine is in the function entered with `rsp == r`, whose return address is still in place: `rsp` is `depth` below `r`, and the words at `r - offs[j]`
/// are `vals[j]`. `stk` bytes below `r` are the function's.
pub open spec fn seated(img: Image, lay: Layout, stk: u64, t: MState, depth: u64, offs: Seq<u64>, vals: Seq<u64>) -> bool {
    let r = lay.rsp;
    &&& loaded(img, lay.base, t) && state_ok(t) && !t.df && r % 16 == 8 && r + 8 <= u64::MAX && depth <= stk <= r && t.gpr[4] == r - depth
    &&& forall|x: u64| r - stk <= x < r + 8 ==> #[trigger] t.mem.dom().contains(x) && (x < r ==> t.wr.contains(x))
    &&& le_bytes(t.mem, r, 8) == lay.ret
    &&& vals.len() == offs.len() && forall|j: int| 0 <= j < offs.len() ==> 8 <= #[trigger] offs[j] <= stk && le_bytes(t.mem, (r - offs[j]) as u64, 8) == vals[j]
}

/// The walk's first state: the registers and the words are variables.
pub open spec fn m_mid(ns: Seq<Node>, m: MS, pc: u64, depth: u64, offs: Seq<u64>) -> bool {
    let g = m.g@;
    &&& g.len() == 16 && forall|i: int| 0 <= i < 16 ==> (#[trigger] g[i]) < ns.len()
    &&& forall|i: int| 0 <= i < 16 && i != 4 ==> ns[#[trigger] g[i] as int] == Node::Var(reg_v(i))
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, g[4]) == wrap(q.vars[3] - depth)
    &&& m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && m.log@.len() == 0 && m.x@.len() == 0 && m.pc == pc
    &&& m.stk@.len() == offs.len() && offs.len() < 1000 && forall|j: int| 0 <= j < offs.len() ==> {
        let c = #[trigger] m.stk@[j];
        c.off == offs[j] && c.n == 8 && c.t < ns.len() && ns[c.t as int] == Node::Var((V_CUT + j) as usize)
    }
}

fn cells_x(a: &mut Arena, offs: &Vec<u64>) -> (stk: Vec<Slot>)
    requires old(a).wf(), offs@.len() < 1000,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), stk@.len() == offs@.len(),
        forall|j: int| 0 <= j < offs@.len() ==> {
            let c = #[trigger] stk@[j];
            c.off == offs@[j] && c.n == 8 && c.t < final(a).ns@.len() && final(a).ns@[c.t as int] == Node::Var((V_CUT + j) as usize)
        },
{
    let mut stk: Vec<Slot> = Vec::new();
    let mut k: usize = 0;
    while k < offs.len()
        invariant
            k <= offs@.len() < 1000, a.wf(), ext(*old(a), *a), stk@.len() == k,
            forall|j: int| 0 <= j < k ==> {
                let c = #[trigger] stk@[j];
                c.off == offs@[j] && c.n == 8 && c.t < a.ns@.len() && a.ns@[c.t as int] == Node::Var((V_CUT + j) as usize)
            },
        decreases offs@.len() - k,
    {
        let ghost a1 = *a;
        let t = intern(a, Node::Var(V_CUT + k));
        proof {
            lemma_ext_trans(*old(a), a1, *a);
            assert forall|j: int| 0 <= j < k implies (#[trigger] stk@[j]).t < a.ns@.len() && a.ns@[stk@[j].t as int] == Node::Var((V_CUT + j) as usize) by { assert(a1.ns@[stk@[j].t as int] == a.ns@[stk@[j].t as int]); }
        }
        stk.push(Slot { off: offs[k], n: 8, t });
        k += 1;
    }
    stk
}

/// All offsets are of words in the frame.
fn offs_x(offs: &Vec<u64>, stk: u64) -> (r: bool)
    ensures r ==> forall|j: int| 0 <= j < offs@.len() ==> 8 <= #[trigger] offs@[j] <= stk,
{
    let mut k: usize = 0;
    while k < offs.len()
        invariant k <= offs@.len(), forall|j: int| 0 <= j < k ==> 8 <= #[trigger] offs@[j] <= stk,
        decreases offs@.len() - k,
    {
        if offs[k] < 8 || offs[k] > stk { return false; }
        k += 1;
    }
    true
}

proof fn lemma_down(r: u64, depth: u64)
    ensures op_val(Op::Add, r, 0u64.wrapping_sub(depth)) == wrap(r - depth),
{
}

pub fn mid_x(pc: u64, depth: u64, offs: &Vec<u64>, stk: u64) -> (r: Option<(Arena, MS)>)
    ensures r matches Some((a, m)) ==> a.wf() && m_mid(a.ns@, m, pc, depth, offs@) && ms_in(a.ns@, stk, m),
{
    hide(op_val);
    hide(wrap);
    if offs.len() >= 1000 || !offs_x(offs, stk) { return None; }
    let mut a = Arena { ns: Vec::new() };
    let mut g = regs_x(&mut a);
    let ghost (g0, a0) = (g@, a);
    let b = intern(&mut a, Node::Var(V_RSP));
    let ghost a1 = a;
    let sp = bin_c(&mut a, Op::Add, b, 0u64.wrapping_sub(depth), FUEL);
    let ghost a2 = a;
    let stk = cells_x(&mut a, offs);
    g.set(4, sp);
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk, pc, log: Vec::new(), x: Vec::new(), hs: Vec::new() };
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a);
        lemma_ext(a2, a);
        assert forall|i: int| 0 <= i < 16 implies (#[trigger] m.g@[i]) < a.ns@.len() by { assert(g0[i] < a0.ns@.len()); }
        assert forall|i: int| 0 <= i < 16 && i != 4 implies a.ns@[#[trigger] m.g@[i] as int] == Node::Var(reg_v(i)) by { assert(m.g@[i] == g0[i]); assert(a0.ns@[g0[i] as int] == a.ns@[g0[i] as int]); }
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, m.g@[4]) == wrap(q.vars[3] - depth) by {
            assert(val(a2.ns@, q, sp) == val(a.ns@, q, sp));
            assert(val(a1.ns@, q, b) == q.vars[3]);
            lemma_down(q.vars[3], depth);
        }
    }
    Some((a, m))
}

// ---- where it must end ----

/// A value: a variable, a number, the address of an image offset, an address in the frame, that far below the entry's `rsp`, or the lesser of two variables.
#[derive(Clone, Copy)]
pub enum Ex { V(usize), K(u64), A(u64), S(u64), Min(usize, usize) }

pub open spec fn ex_val(q: Rho, e: Ex) -> u64 {
    match e {
        Ex::V(k) => q.vars[k as int],
        Ex::K(c) => c,
        Ex::A(c) => wrap(q.vars[0] + c),
        Ex::S(d) => wrap(q.vars[3] - d),
        Ex::Min(x, y) => if q.vars[y as int] < q.vars[x as int] { q.vars[y as int] } else { q.vars[x as int] },
    }
}

pub open spec fn is_ex(ns: Seq<Node>, fixed: bool, nv: nat, t: usize, e: Ex) -> bool {
    t < ns.len() && forall|q: Rho| q.vars.len() >= V_CUT + nv && (fixed ==> q.vars[0] == 0) ==> #[trigger] val(ns, q, t) == ex_val(q, e)
}

/// `t` is `x ^ ((y ^ x) & (0 - (y < x)))`, as CMOV gives it.
fn is_min_x(a: &Arena, nv: usize, t: usize, x: usize, y: usize) -> (r: bool)
    requires a.wf(), nv < 1000, t < a.ns@.len(),
    ensures r ==> is_ex(a.ns@, false, nv as nat, t, Ex::Min(x, y)) && x < V_CUT + nv && y < V_CUT + nv,
{
    if x >= V_CUT + nv || y >= V_CUT + nv { return false; }
    let ghost ns = a.ns@;
    proof { assert(node_ok(ns[t as int], t as int)); }
    let (x1, n) = match a.ns[t] { Node::Bin(Op::Xor, p, q) => (p, q), _ => return false };
    proof { assert(node_ok(ns[n as int], n as int)); }
    let (d, m) = match a.ns[n] { Node::Bin(Op::And, p, q) => (p, q), _ => return false };
    proof { assert(node_ok(ns[d as int], d as int)); assert(node_ok(ns[m as int], m as int)); }
    let (y1, x2) = match a.ns[d] { Node::Bin(Op::Xor, p, q) => (p, q), _ => return false };
    let (z, l) = match a.ns[m] { Node::Bin(Op::Sub, p, q) => (p, q), _ => return false };
    proof { assert(node_ok(ns[l as int], l as int)); }
    let (y2, x3) = match a.ns[l] { Node::Bin(Op::Lt, p, q) => (p, q), _ => return false };
    let c = match a.ns[z] { Node::Const(c) => c, _ => return false };
    let r = c == 0 && is_var(a, x1, x) && is_var(a, x2, x) && is_var(a, x3, x) && is_var(a, y1, y) && is_var(a, y2, y);
    proof {
        if r {
            lemma_node_bin(*a, t, Op::Xor, x1, n);
            lemma_node_bin(*a, n, Op::And, d, m);
            lemma_node_bin(*a, d, Op::Xor, y1, x2);
            lemma_node_bin(*a, m, Op::Sub, z, l);
            lemma_node_bin(*a, l, Op::Lt, y2, x3);
            assert forall|q: Rho| q.vars.len() >= V_CUT + nv implies #[trigger] val(ns, q, t) == ex_val(q, Ex::Min(x, y)) by {
                let (u, v) = (q.vars[x as int], q.vars[y as int]);
                assert(val(ns, q, x1) == u && val(ns, q, x2) == u && val(ns, q, x3) == u && val(ns, q, y1) == v && val(ns, q, y2) == v && val(ns, q, z) == 0);
                assert(val(ns, q, l) == if v < u { 1u64 } else { 0u64 });
                assert(val(ns, q, m) == if v < u { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
                assert(u ^ ((v ^ u) & 0xffff_ffff_ffff_ffffu64) == v) by (bit_vector);
                assert(u ^ ((v ^ u) & 0u64) == u) by (bit_vector);
            }
        }
    }
    r
}

fn is_ex_x(img: &Image, a: &Arena, nv: usize, t: usize, e: Ex) -> (r: bool)
    requires a.wf(), nv < 1000,
    ensures r ==> is_ex(a.ns@, img.fixed, nv as nat, t, e),
{
    if t >= a.ns.len() { return false; }
    match e {
        Ex::V(k) => {
            let r = k < V_CUT + nv && is_var(a, t, k);
            proof { if r { assert forall|q: Rho| q.vars.len() >= V_CUT + nv implies #[trigger] val(a.ns@, q, t) == ex_val(q, e) by {} } }
            r
        },
        Ex::K(c) => match as_const(a, t) { Some(v) => { proof { lemma_node_const(*a, t, v); } v == c }, None => false },
        Ex::Min(x, y) => is_min_x(a, nv, t, x, y),
        Ex::A(c) => is_addr(img, a, t, c),
        Ex::S(d) => match resolve(a, t) {
            Some(c) => {
                proof { assert forall|q: Rho| q.vars.len() >= V_CUT && c == 0u64.wrapping_sub(d) implies #[trigger] val(a.ns@, q, t) == ex_val(q, e) by { assert(val(a.ns@, q, t) == wrap(q.vars[3] + c)); } }
                c == 0u64.wrapping_sub(d)
            },
            None => false,
        },
    }
}

/// What a way must come to: the place, or the return; the registers; the words of the frame.
pub struct Want { pub ret: bool, pub pc: u64, pub regs: Vec<(usize, Ex)>, pub words: Vec<(u64, Ex)> }

#[verifier::ext_equal]
pub struct WantV { pub ret: bool, pub pc: u64, pub regs: Seq<(usize, Ex)>, pub words: Seq<(u64, Ex)> }

impl View for Want {
    type V = WantV;

    open spec fn view(&self) -> WantV { WantV { ret: self.ret, pc: self.pc, regs: self.regs@, words: self.words@ } }
}

pub open spec fn wants_v(ts: Seq<(Rax, Want)>) -> Seq<(Rax, WantV)> { Seq::new(ts.len(), |i: int| (ts[i].0, ts[i].1@)) }

pub open spec fn word_is(ns: Seq<Node>, fixed: bool, nv: nat, m: MS, off: u64, e: Ex) -> bool {
    exists|i: int| 0 <= i < m.stk@.len() && (#[trigger] m.stk@[i]).off == off && m.stk@[i].n == 8 && is_ex(ns, fixed, nv, m.stk@[i].t, e)
}

/// The way `w` comes to `t`, with nothing written outside the frame.
pub open spec fn comes(ns: Seq<Node>, fixed: bool, nv: nat, w: Way, t: WantV) -> bool {
    &&& w.ret == t.ret && (!t.ret ==> w.m.pc == t.pc) && w.m.log@.len() == 0 && w.m.g@.len() == 16
    &&& forall|k: int| 0 <= k < t.regs.len() ==> (#[trigger] t.regs[k]).0 < 16 && is_ex(ns, fixed, nv, w.m.g@[t.regs[k].0 as int], t.regs[k].1)
    &&& forall|k: int| 0 <= k < t.words.len() ==> word_is(ns, fixed, nv, w.m, (#[trigger] t.words[k]).0, t.words[k].1)
}

fn word_x(img: &Image, a: &Arena, nv: usize, m: &MS, off: u64, e: Ex) -> (r: bool)
    requires a.wf(), nv < 1000,
    ensures r ==> word_is(a.ns@, img.fixed, nv as nat, *m, off, e),
{
    let mut i: usize = 0;
    while i < m.stk.len()
        invariant a.wf(), nv < 1000,
        decreases m.stk@.len() - i,
    {
        if m.stk[i].off == off && m.stk[i].n == 8 {
            let r = is_ex_x(img, a, nv, m.stk[i].t, e);
            proof { if r { assert(m.stk@[i as int].off == off); } }
            return r;
        }
        i += 1;
    }
    false
}

pub fn comes_x(img: &Image, a: &Arena, nv: usize, w: &Way, t: &Want) -> (r: bool)
    requires a.wf(), nv < 1000, w.m.g@.len() == 16,
    ensures r ==> comes(a.ns@, img.fixed, nv as nat, *w, t@),
{
    if w.ret != t.ret || (!t.ret && w.m.pc != t.pc) || w.m.log.len() != 0 { return false; }
    let mut k: usize = 0;
    while k < t.regs.len()
        invariant
            a.wf(), nv < 1000, w.m.g@.len() == 16, k <= t.regs@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] t.regs@[j]).0 < 16 && is_ex(a.ns@, img.fixed, nv as nat, w.m.g@[t.regs@[j].0 as int], t.regs@[j].1),
        decreases t.regs@.len() - k,
    {
        let (r, e) = t.regs[k];
        if r >= 16 || !is_ex_x(img, a, nv, w.m.g[r], e) { return false; }
        k += 1;
    }
    let mut k: usize = 0;
    while k < t.words.len()
        invariant a.wf(), nv < 1000, k <= t.words@.len(), forall|j: int| 0 <= j < k ==> word_is(a.ns@, img.fixed, nv as nat, w.m, (#[trigger] t.words@[j]).0, t.words@[j].1),
        decreases t.words@.len() - k,
    {
        let (o, e) = t.words[k];
        if !word_x(img, a, nv, &w.m, o, e) { return false; }
        k += 1;
    }
    true
}

// ---- the run ----

/// The valuation of the walk from `t`.
pub open spec fn q_mid(gs: Seq<Rg>, lay: Layout, t: MState, vals: Seq<u64>) -> Rho { vq(gs, lay, t, vals) }

/// The run a caller of the function is in, seen as one through the code of `g`.
pub open spec fn fix_at(z: Fix, g: Gl, base: u64) -> Fix { Fix { at: wrap(base + g.sym), bs: g.code@, sp: 0, ..z } }

/// `u` is where the machine comes from `t`: as `w` says, and as it was but for registers, flags and the frame.
pub open spec fn came_to(img: Image, lay: Layout, stk: u64, t: MState, vals: Seq<u64>, u: MState, w: WantV) -> bool {
    let q = q_mid(seq![], lay, t, vals);
    &&& state_ok(u) && !u.df && u.wr == t.wr && u.mem.dom() == t.mem.dom() && loaded(img, lay.base, u)
    &&& forall|x: u64| !(lay.rsp - stk <= x < lay.rsp) ==> #[trigger] u.mem[x] == t.mem[x]
    &&& if w.ret { u.rip == lay.ret && u.gpr[4] == wrap(lay.rsp + 8) } else { u.rip == wrap(lay.base + w.pc) }
    &&& forall|k: int| 0 <= k < w.regs.len() && !(w.ret && w.regs[k].0 == 4) ==> u.gpr[(#[trigger] w.regs[k]).0 as int] == ex_val(q, w.regs[k].1)
    &&& forall|k: int| 0 <= k < w.words.len() ==> le_bytes(u.mem, (lay.rsp - (#[trigger] w.words[k]).0) as u64, 8) == ex_val(q, w.words[k].1)
}

/// The walk from the middle at `pc`, checked.
pub open spec fn walk_mid(img: Image, g: Gl, stk: u64, pc: u64, depth: u64, offs: Seq<u64>, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>) -> bool {
    &&& holds_g(img, g) && g.up == 0 && g.stk == stk && m_mid(n0, m, pc, depth, offs) && walked(g, n0, seq![], m, seq![], n1, ws)
}

/// The walk's first state describes the machine.
#[verifier::spinoff_prover]
proof fn lemma_here_mid(img: Image, g: Gl, z: Fix, lay: Layout, stk: u64, t: MState, pc: u64, depth: u64, offs: Seq<u64>, vals: Seq<u64>, ns: Seq<Node>, m: MS)
    requires
        seated(img, lay, stk, t, depth, offs, vals), t.rip == wrap(lay.base + pc), holds_g(img, g), g.up == 0, g.stk == stk, m_mid(ns, m, pc, depth, offs), z.ctx == crate::abi::ctx_of(img, lay), lay.rsp <= z.rsp0, z.rsp0 + 8 <= u64::MAX,
    ensures here(g, fix_at(z, g, lay.base), ns, q_mid(g.gs@, lay_of(lay, stk), t, vals), lay_of(lay, stk), t, seq![], m, seq![], t, t, 0),
{
    hide(loaded);
    hide(holds);
    let y = fix_at(z, g, lay.base);
    let l2 = lay_of(lay, stk);
    let q = q_mid(g.gs@, l2, t, vals);
    lemma_holds(img, g.sym, y, lay.base, t);
    reveal(grown);
    assert(rgs_ok(seq![], l2, t));
    assert(g.gs@.take(0) =~= seq![]);
    lemma_roms(img, seq![], g.gs@, l2, t);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == t.gpr[i] by {}
    assert(q.vars[0] == lay.base && q.vars[3] == lay.rsp);
    assert(pinv(q, l2, t));
    assert(writable(t, (l2.rsp - l2.stk) as u64, l2.stk as nat)) by {
        assert forall|k: int| 0 <= k < l2.stk implies t.wr.contains(#[trigger] wrap((l2.rsp - l2.stk) as u64 + k)) by {
            let x = (lay.rsp - stk + k) as u64;
            assert(wrap((l2.rsp - l2.stk) as u64 + k) == x);
            assert(t.mem.dom().contains(x));
        }
    }
    assert(mem_rel(l2, t, t));
    assert(lmem(ns, q, m.log@) == t.mem);
    assert forall|i: int| 0 <= i < 16 implies t.gpr[i] == val(ns, q, #[trigger] m.g@[i]) by {
        if i != 4 { assert(ns[m.g@[i] as int] == Node::Var(reg_v(i))); assert(q.vars[V_GPR + i] == t.gpr[i]); }
    }
    assert forall|j: int| 0 <= j < m.stk@.len() implies le_bytes(t.mem, (l2.rsp - (#[trigger] m.stk@[j]).off) as u64, m.stk@[j].n as nat) == val(ns, q, m.stk@[j].t) by {
        assert(q.vars[(V_CUT + j) as int] == vals[j]);
        assert(offs[j] == m.stk@[j].off);
    }
    assert(mrel(ns, q, l2, t, m, t));
    lemma_goes_refl(y, t);
    assert(sl_vals(ns, q, seq![]) =~= seq![]);
}

/// What `mrel` at the end of a way that comes to `w` says without terms.
#[verifier::spinoff_prover]
proof fn lemma_comes(img: Image, g: Gl, lay: Layout, stk: u64, t: MState, depth: u64, offs: Seq<u64>, vals: Seq<u64>, ns: Seq<Node>, y: Way, w: WantV, u: MState)
    requires
        seated(img, lay, stk, t, depth, offs, vals), comes(ns, img.fixed, vals.len(), y, w),
        came(g, ns, q_mid(g.gs@, lay_of(lay, stk), t, vals), lay_of(lay, stk), t, y, u),
    ensures came_to(img, lay, stk, t, vals, u, w),
{
    hide(is_ex);
    hide(rgs_ok);
    let l2 = lay_of(lay, stk);
    let (q, q1) = (q_mid(g.gs@, l2, t, vals), q_mid(seq![], lay, t, vals));
    assert(q.vars =~= q1.vars);
    assert(img.fixed ==> lay.base == 0);
    assert forall|e: Ex, x: usize| #[trigger] is_ex(ns, img.fixed, vals.len(), x, e) implies val(ns, q, x) == ex_val(q1, e) by { reveal(is_ex); }
    assert forall|x: u64| !(lay.rsp - stk <= x < lay.rsp) implies #[trigger] u.mem[x] == t.mem[x] by { assert(!crate::tv_sym::own(l2, x)); }
    assert forall|x: u64| !t.wr.contains(x) implies #[trigger] u.mem[x] == t.mem[x] by { if lay.rsp - stk <= x < lay.rsp { assert(t.mem.dom().contains(x)); } }
    lemma_still_loaded(img, lay.base, t, u);
    assert forall|k: int| 0 <= k < w.regs.len() && !(w.ret && w.regs[k].0 == 4) implies u.gpr[(#[trigger] w.regs[k]).0 as int] == ex_val(q1, w.regs[k].1) by {
        let i = w.regs[k].0 as int;
        assert(u.gpr[i] == val(ns, q, y.m.g@[i]));
    }
    assert forall|k: int| 0 <= k < w.words.len() implies le_bytes(u.mem, (lay.rsp - (#[trigger] w.words[k]).0) as u64, 8) == ex_val(q1, w.words[k].1) by {
        let (o, e) = w.words[k];
        assert(word_is(ns, img.fixed, vals.len(), y.m, o, e));
        let i = choose|i: int| 0 <= i < y.m.stk@.len() && (#[trigger] y.m.stk@[i]).off == o && y.m.stk@[i].n == 8 && is_ex(ns, img.fixed, vals.len(), y.m.stk@[i].t, e);
        assert(le_bytes(u.mem, (l2.rsp - y.m.stk@[i].off) as u64, 8) == val(ns, q, y.m.stk@[i].t));
    }
}

/// **A walk from the middle**: the machine takes one of the ways, `k`, whose facts hold of `t`, and comes where any `w` that the way was checked for says.
#[verifier::spinoff_prover]
pub proof fn thm_mid(img: Image, g: Gl, z: Fix, lay: Layout, stk: u64, t: MState, pc: u64, depth: u64, offs: Seq<u64>, vals: Seq<u64>, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>)
    -> (r: (int, MState, Seq<Leak>, nat))
    requires
        walk_mid(img, g, stk, pc, depth, offs, n0, m, n1, ws), seated(img, lay, stk, t, depth, offs, vals), t.rip == wrap(lay.base + pc), z.ctx == crate::abi::ctx_of(img, lay), lay.rsp <= z.rsp0, z.rsp0 + 8 <= u64::MAX,
    ensures ({
        let (k, u, tr, n) = r;
        &&& 0 <= k < ws.len() && goes(fix_at(z, g, lay.base), t, u, tr, n)
        &&& facts_ok(n1, q_mid(g.gs@, lay_of(lay, stk), t, vals), ws[k].facts@)
        &&& forall|w: WantV| #[trigger] comes(n1, img.fixed, vals.len(), ws[k], w) ==> came_to(img, lay, stk, t, vals, u, w)
    }),
{
    hide(seated);
    hide(holds_g);
    hide(m_mid);
    hide(came);
    let (y, l2) = (fix_at(z, g, lay.base), lay_of(lay, stk));
    let q = q_mid(g.gs@, l2, t, vals);
    lemma_here_mid(img, g, z, lay, stk, t, pc, depth, offs, vals, n0, m);
    reveal(walked);
    let (k, u, n) = choose|k: int, u: MState, n: nat| 0 <= k < ws.len() && #[trigger] ends(g, y, n1, q, l2, t, ws[k], t, u, n);
    assert forall|w: WantV| #[trigger] comes(n1, img.fixed, vals.len(), ws[k], w) implies came_to(img, lay, stk, t, vals, u, w) by {
        lemma_comes(img, g, lay, stk, t, depth, offs, vals, n1, ws[k], w, u);
    }
    assert(facts_ok(n1, q, ws[k].facts@)) by { reveal(came); }
    (k, u, sl_vals(n1, q, ws[k].ls@), n)
}

// ---- a stretch of code, without terms ----

/// What is known of rax where the stretch begins.
#[derive(Clone, Copy)]
pub enum Rax { Any, Zero, Not }

pub open spec fn rax_is(c: Rax, v: u64) -> bool { match c { Rax::Any => true, Rax::Zero => v == 0, Rax::Not => v != 0 } }

/// The machine is at `pc` in the function entered at `lay`, in a run that ends there or in a caller.
pub open spec fn starts(img: Image, z: Fix, lay: Layout, stk: u64, t: MState, pc: u64, depth: u64, offs: Seq<u64>, vals: Seq<u64>) -> bool {
    seated(img, lay, stk, t, depth, offs, vals) && t.rip == wrap(lay.base + pc) && z.ctx == crate::abi::ctx_of(img, lay) && lay.rsp <= z.rsp0 && z.rsp0 + 8 <= u64::MAX
}

pub open spec fn leaps(img: Image, z: Fix, lay: Layout, stk: u64, t: MState, vals: Seq<u64>, w: (Rax, WantV), u: MState) -> bool {
    rax_is(w.0, t.gpr[0]) && came_to(img, lay, stk, t, vals, u, w.1) && reaches(z, t, u)
}

/// `n` steps lead from `t` to `u`, with no system call, whatever the number of the next one.
pub open spec fn steps_to(z: Fix, t: MState, u: MState, tr: Seq<Leak>, n: nat) -> bool { forall|k: nat| #[trigger] leads(z, t, k, u, tr, seq![], n) }

pub open spec fn reaches(z: Fix, t: MState, u: MState) -> bool { exists|tr: Seq<Leak>, n: nat| #[trigger] steps_to(z, t, u, tr, n) }

pub proof fn lemma_reaches(z: Fix, a: MState, b: MState, c: MState)
    requires reaches(z, a, b), reaches(z, b, c),
    ensures reaches(z, a, c),
{
    let (t1, n1) = choose|tr: Seq<Leak>, n: nat| #[trigger] steps_to(z, a, b, tr, n);
    let (t2, n2) = choose|tr: Seq<Leak>, n: nat| #[trigger] steps_to(z, b, c, tr, n);
    let e = Seq::<(MState, MState)>::empty();
    assert forall|k: nat| #[trigger] leads(z, a, k, c, t1 + t2, seq![], n1 + n2) by {
        assert(leads(z, a, k, b, t1, seq![], n1) && leads(z, b, k + e.len(), c, t2, seq![], n2));
        lemma_leads_trans(z, a, k, b, t1, e, n1, c, t2, e, n2);
        assert(e + e =~= e);
    }
    assert(steps_to(z, a, c, t1 + t2, n1 + n2));
}

/// **The stretch from `pc`** comes to one of `ws`, from every state.
#[verifier::opaque]
pub open spec fn leap(img: Image, stk: u64, pc: u64, depth: u64, offs: Seq<u64>, ws: Seq<(Rax, WantV)>) -> bool {
    forall|z: Fix, lay: Layout, t: MState, vals: Seq<u64>| #[trigger] starts(img, z, lay, stk, t, pc, depth, offs, vals)
        ==> exists|j: int, u: MState| 0 <= j < ws.len() && #[trigger] leaps(img, z, lay, stk, t, vals, ws[j], u)
}

pub open spec fn way_rax(ns: Seq<Node>, w: Way, c: Rax) -> bool { forall|q: Rho| q.vars.len() >= V_CUT && #[trigger] facts_ok(ns, q, w.facts@) ==> rax_is(c, q.vars[V_GPR as int]) }

/// `t` is `rax == 0`.
fn is_test(a: &Arena, t: usize) -> (r: bool)
    requires a.wf(),
    ensures r ==> t < a.ns@.len() && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a.ns@, q, t) == if q.vars[V_GPR as int] == 0 { 1u64 } else { 0 },
{
    if t >= a.ns.len() { return false; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Eq, x, y) => {
            let r = is_var(a, x, V_GPR) && as_const(a, y) == Some(0);
            proof { if r { lemma_node_bin(*a, t, Op::Eq, x, y); lemma_node_const(*a, y, 0); } }
            r
        },
        _ => false,
    }
}

fn way_rax_x(a: &Arena, w: &Way, c: Rax) -> (r: bool)
    requires a.wf(),
    ensures r ==> way_rax(a.ns@, *w, c),
{
    let want = match c { Rax::Any => return true, Rax::Zero => 1u64, Rax::Not => 0 };
    let mut k: usize = 0;
    while k < w.facts.len()
        invariant a.wf(), want == (if c is Zero { 1u64 } else { 0 }), !(c is Any),
        decreases w.facts@.len() - k,
    {
        let f = w.facts[k];
        if f.v == want && is_test(a, f.t) {
            proof {
                assert forall|q: Rho| q.vars.len() >= V_CUT && #[trigger] facts_ok(a.ns@, q, w.facts@) implies rax_is(c, q.vars[V_GPR as int]) by { assert(val(a.ns@, q, w.facts@[k as int].t) == w.facts@[k as int].v); }
            }
            return true;
        }
        k += 1;
    }
    false
}

pub open spec fn way_ok(ns: Seq<Node>, fixed: bool, nv: nat, w: Way, ts: Seq<(Rax, WantV)>, j: int) -> bool { 0 <= j < ts.len() && way_rax(ns, w, ts[j].0) && comes(ns, fixed, nv, w, ts[j].1) }

/// The way comes to one of `ts`.
pub open spec fn way_fits(ns: Seq<Node>, fixed: bool, nv: nat, w: Way, ts: Seq<(Rax, WantV)>) -> bool { exists|j: int| #[trigger] way_ok(ns, fixed, nv, w, ts, j) }

fn way_ok_x(img: &Image, a: &Arena, nv: usize, w: &Way, ts: &Vec<(Rax, Want)>) -> (r: bool)
    requires a.wf(), nv < 1000, w.m.g@.len() == 16,
    ensures r ==> way_fits(a.ns@, img.fixed, nv as nat, *w, wants_v(ts@)),
{
    let mut j: usize = 0;
    while j < ts.len()
        invariant a.wf(), nv < 1000, w.m.g@.len() == 16,
        decreases ts@.len() - j,
    {
        if way_rax_x(a, w, ts[j].0) && comes_x(img, a, nv, w, &ts[j].1) {
            proof { assert(way_ok(a.ns@, img.fixed, nv as nat, *w, wants_v(ts@), j as int)); }
            return true;
        }
        j += 1;
    }
    false
}

#[verifier::spinoff_prover]
proof fn lemma_leap(img: Image, g: Gl, stk: u64, pc: u64, depth: u64, offs: Seq<u64>, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>, ts: Seq<(Rax, WantV)>)
    requires walk_mid(img, g, stk, pc, depth, offs, n0, m, n1, ws), forall|k: int| 0 <= k < ws.len() ==> way_fits(n1, img.fixed, offs.len(), #[trigger] ws[k], ts),
    ensures leap(img, stk, pc, depth, offs, ts),
{
    hide(walk_mid);
    hide(came_to);
    hide(comes);
    reveal(leap);
    assert forall|z: Fix, lay: Layout, t: MState, vals: Seq<u64>| #[trigger] starts(img, z, lay, stk, t, pc, depth, offs, vals)
        implies exists|j: int, u: MState| 0 <= j < ts.len() && #[trigger] leaps(img, z, lay, stk, t, vals, ts[j], u) by {
        let (k, u, tr, n) = thm_mid(img, g, z, lay, stk, t, pc, depth, offs, vals, n0, m, n1, ws);
        assert(way_fits(n1, img.fixed, offs.len(), ws[k], ts));
        let j = choose|j: int| #[trigger] way_ok(n1, img.fixed, offs.len(), ws[k], ts, j);
        let q = q_mid(g.gs@, lay_of(lay, stk), t, vals);
        assert(q.vars[V_GPR as int] == t.gpr[0]);
        assert(comes(n1, img.fixed, vals.len(), ws[k], ts[j].1));
        assert forall|i: nat| #[trigger] leads(z, t, i, u, tr, seq![], n) by { lemma_leads_goes(z, fix_at(z, g, lay.base), t, i, u, tr, n); }
        assert(steps_to(z, t, u, tr, n));
        assert(leaps(img, z, lay, stk, t, vals, ts[j], u));
    }
}

fn clone_u(v: &Vec<u64>) -> (r: Vec<u64>)
    ensures r@ == v@,
{
    let mut r: Vec<u64> = Vec::new();
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), r@ =~= v@.take(k as int),
        decreases v@.len() - k,
    {
        r.push(v[k]);
        k += 1;
    }
    r
}

/// Walks from `pc` to `stops` and the return, and checks each way for one of `ts`.
pub fn check_leap(img: &Image, stk: u64, pc: u64, depth: u64, offs: &Vec<u64>, stops: &Vec<u64>, ts: &Vec<(Rax, Want)>) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> leap(*img, stk, pc, depth, offs@, wants_v(ts@)),
{
    hide(holds);
    let none: Vec<Rg> = Vec::new();
    proof { assert(none@ =~= seq![]); }
    let g = match code_of_x(img, pc, stk, 0, none, clone_u(stops)) { Some(g) => g, None => return false };
    let (mut a, m) = match mid_x(pc, depth, offs, stk) { Some(x) => x, None => return false };
    if offs.len() >= 1000 { return false; }
    let ghost (n0, m0) = (a.ns@, m);
    let mut ws: Vec<Way> = Vec::new();
    let (fs, ls): (Vec<Fact>, Vec<SL>) = (Vec::new(), Vec::new());
    proof { assert(fs@ =~= seq![] && ls@ =~= seq![]); }
    if !walk(&g, &mut a, fs, m, ls, &mut ws, 64) { return false; }
    let mut k: usize = 0;
    while k < ws.len()
        invariant
            a.wf(), offs@.len() < 1000, k <= ws@.len(), ways_in(a.ns@, g.stk, ws@),
            forall|i: int| 0 <= i < k ==> way_fits(a.ns@, img.fixed, offs@.len(), #[trigger] ws@[i], wants_v(ts@)),
        decreases ws@.len() - k,
    {
        proof { assert(way_in(a.ns@, g.stk, ws@[k as int])); }
        if !way_ok_x(img, &a, offs.len(), &ws[k], ts) { return false; }
        k += 1;
    }
    proof { lemma_leap(*img, g, stk, pc, depth, offs@, n0, m0, a.ns@, ws@, wants_v(ts@)); }
    true
}

/// Where the call that the stretch makes returns to: the word at the bottom of the frame. Nothing is claimed of it, the check has to find it there.
pub fn back_of(img: &Image, stk: u64, pc: u64, depth: u64, offs: &Vec<u64>, stops: &Vec<u64>) -> (r: Option<u64>)
    requires segs_apart(*img),
{
    let g = match code_of_x(img, pc, stk, 0, Vec::new(), clone_u(stops)) { Some(g) => g, None => return None };
    let (mut a, m) = match mid_x(pc, depth, offs, stk) { Some(x) => x, None => return None };
    let mut ws: Vec<Way> = Vec::new();
    let (fs, ls): (Vec<Fact>, Vec<SL>) = (Vec::new(), Vec::new());
    if !walk(&g, &mut a, fs, m, ls, &mut ws, 64) { return None; }
    let mut k: usize = 0;
    while k < ws.len()
        invariant a.wf(),
        decreases ws@.len() - k,
    {
        if !ws[k].ret {
            let mut i: usize = 0;
            while i < ws[k].m.stk.len()
                invariant a.wf(), k < ws@.len(),
                decreases ws@[k as int].m.stk@.len() - i,
            {
                let c = ws[k].m.stk[i];
                if c.off == stk && c.n == 8 && c.t < a.ns.len() { return crate::tv_step_ro::off_base(&a, c.t); }
                i += 1;
            }
        }
        k += 1;
    }
    None
}

} // verus!
