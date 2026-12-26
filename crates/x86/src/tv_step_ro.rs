//! `tv_step`'s reads of the image's constants (`tv_rom`): the address is the load base plus a constant once the path's facts are
//! put in, so an entry of a jump table is known on each arm; of the argument words above the return address; and the indirect JMP to an address known that way.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_ctl::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
use crate::tv_mx::simp;
use crate::tv_step::Go;
#[cfg(verus_keep_ghost)]
use crate::tv_step::rebased;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_opnd::*;
use crate::tv_step_rg::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `t` is the load base plus this constant.
pub fn off_base(a: &Arena, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t),
    ensures r matches Some(c) ==> forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a.ns@, q, t) == wrap(q.vars[0] + c),
{
    match a.ns[t] {
        Node::Var(V_BASE) => Some(0),
        Node::Bin(Op::Add, x, y) => {
            proof { lemma_node_bin(*a, t, Op::Add, x, y); }
            match (a.ns[x], as_const(a, y)) {
                (Node::Var(V_BASE), Some(c)) => {
                    proof { lemma_node_const(*a, y, c); }
                    Some(c)
                },
                _ => None,
            }
        },
        _ => None,
    }
}

/// The region is the word of `w` bytes at `at` with the value `v`.
pub open spec fn is_word(g: Rg, at: u64, v: u64, rel: bool, w: u8) -> bool { g.len matches RLen::Rom { at: a, v: x, rel: r, .. } && a == at && x == v && r == rel && g.w == w }

/// The value of the word of `gs` at `base + c`.
fn find_rom(gs: &Vec<Rg>, c: u64, n: u8) -> (r: Option<(u64, bool)>)
    ensures r matches Some((v, rel)) ==> exists|k: int| 0 <= k < gs@.len() && is_word(#[trigger] gs@[k], c, v, rel, n),
{
    let mut k: usize = 0;
    while k < gs.len()
        decreases gs@.len() - k,
    {
        let g = gs[k];
        if let RLen::Rom { at, v, rel, .. } = g.len {
            if at == c && g.w == n { proof { assert(is_word(gs@[k as int], c, v, rel, n)); } return Some((v, rel)); }
        }
        k += 1;
    }
    None
}

/// The word is in the state as in the image: nothing may write it.
proof fn lemma_rom_read(gs: Seq<Rg>, may: ISet<(u64, bool)>, lay: Layout, s0: MState, s: MState, k: int, at: u64, v: u64, rel: bool)
    requires
        rgs_ok(gs, lay, s0), 0 <= k < gs.len(), is_word(gs[k], at, v, rel, gs[k].w), mem_rel(lay, s0, s), same_off(gs, may, lay, s0, s.mem), may_ok(may, lay, s0),
    ensures ({
        let (ad, n) = (wrap(lay.base + at), gs[k].w);
        n_ok(n) && mapped(s, ad, n as nat) && le_bytes(s.mem, ad, n as nat) == if rel { wrap(lay.base + v) as nat } else { v as nat % bmod(n) }
    }),
{
    assert(rg_ok(gs[k], lay, s0));
    let n = gs[k].w;
    let ad = wrap(lay.base + at);
    assert forall|j: int| 0 <= j < n implies s.mem.dom().contains(#[trigger] wrap(ad + j)) && s.mem[wrap(ad + j)] == s0.mem[wrap(ad + j)] by {
        assert(wrap(ad + j) == wrap(lay.base + at + j));
        let a = wrap(lay.base + at + j);
        assert(s0.mem.dom().contains(a) && !s0.wr.contains(a));
        if own(lay, a) {
            let i = a - (lay.rsp - lay.stk);
            assert(wrap((lay.rsp - lay.stk) as u64 + i) == a);
            assert(s0.wr.contains(wrap((lay.rsp - lay.stk) as u64 + i)));
        }
        if xset(gs, s0, a) { lemma_xset(gs, lay, s0, a); }
        if may.contains((a, true)) { assert(s0.wr.contains(a)); }
    }
    crate::mem_run::lemma_le_same(s.mem, s0.mem, ad, n as nat);
}

/// Every state described reads, at the term `ad`, `n` bytes that are `t`.
pub open spec fn reads_as(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, ad: usize, n: u8, n1: Seq<Node>, t: usize) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| #![trigger pin(q, lay, s0), mem_rel(lay, s0, s)]
        pin(q, lay, s0) && q.gs == gs && facts_ok(n0, q, fs) && mem_rel(lay, s0, s) && same_off(q.gs, q.may, lay, s0, s.mem)
            ==> mapped(s, val(n0, q, ad), n as nat) && le_bytes(s.mem, val(n0, q, ad), n as nat) == val(n1, q, t)
}

/// The word `v` of the image at offset `c`, which is where `ad` is, and `t` its value.
#[verifier::spinoff_prover]
proof fn lemma_sym_rom(gs: Seq<Rg>, fs: Seq<Fact>, a0: Arena, a1: Arena, a2: Arena, ad: usize, u: usize, c: u64, v: u64, rel: bool, n: u8, t: usize)
    requires
        n_ok(n), exists|k: int| 0 <= k < gs.len() && is_word(#[trigger] gs[k], c, v, rel, n),
        forall|q: Rho| facts_ok(a0.ns@, q, fs) ==> #[trigger] val(a1.ns@, q, u) == val(a0.ns@, q, ad),
        forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a1.ns@, q, u) == wrap(q.vars[0] + c),
        forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a2.ns@, q, t) == (if rel { wrap(q.vars[0] + v) } else { (v as nat % bmod(n)) as u64 }),
    ensures reads_as(gs, fs, a0.ns@, ad, n, a2.ns@, t),
{
    let k = choose|k: int| 0 <= k < gs.len() && is_word(#[trigger] gs[k], c, v, rel, n);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #![trigger pin(q, lay, s0), mem_rel(lay, s0, s)]
        pin(q, lay, s0) && q.gs == gs && facts_ok(a0.ns@, q, fs) && mem_rel(lay, s0, s) && same_off(q.gs, q.may, lay, s0, s.mem)
        implies mapped(s, val(a0.ns@, q, ad), n as nat) && le_bytes(s.mem, val(a0.ns@, q, ad), n as nat) == val(a2.ns@, q, t) by {
        lemma_rom_read(gs, q.may, lay, s0, s, k, c, v, rel);
        assert(val(a1.ns@, q, u) == val(a0.ns@, q, ad));
        assert(val(a2.ns@, q, t) == val(a2.ns@, q, t));
    }
}

/// The argument word at `rsp0 + c`.
fn find_arg(gs: &Vec<Rg>, c: u64) -> (r: Option<usize>)
    ensures r matches Some(k) ==> k < V_CUT - V_ARG && c == 8 + 8 * k && exists|j: int| 0 <= j < gs@.len() && (#[trigger] gs@[j]).len == RLen::Arg(k),
{
    let mut j: usize = 0;
    while j < gs.len()
        decreases gs@.len() - j,
    {
        if let RLen::Arg(k) = gs[j].len {
            if k < V_CUT - V_ARG && c == 8 + 8 * k as u64 { proof { assert(gs@[j as int].len == RLen::Arg(k)); } return Some(k); }
        }
        j += 1;
    }
    None
}

/// Nothing in the call writes an argument word.
proof fn lemma_arg_read(q: Rho, lay: Layout, s0: MState, s: MState, j: int, k: usize, n: u8)
    requires
        pin(q, lay, s0), 0 <= j < q.gs.len(), q.gs[j].len == RLen::Arg(k), k < V_CUT - V_ARG, crate::ef_bare::no_x(q.gs), mem_rel(lay, s0, s), same_off(q.gs, q.may, lay, s0, s.mem), n_ok(n),
    ensures ({
        let ad = wrap(lay.rsp + (8 + 8 * k));
        mapped(s, ad, n as nat) && le_bytes(s.mem, ad, n as nat) == q.vars[V_ARG + k] as nat % bmod(n)
    }),
{
    assert(rg_ok(q.gs[j], lay, s0));
    assert(arg_ok(k as int, lay, s0));
    assert(q.vars[V_ARG + k] == lay.args[k as int]);
    let ad = wrap(lay.rsp + (8 + 8 * k));
    assert(ad == lay.rsp + 8 + 8 * k);
    crate::ef_bare::lemma_no_x(q.gs, s0);
    assert forall|i: int| 0 <= i < 8 implies s.mem.dom().contains(#[trigger] wrap(ad + i)) && s.mem[wrap(ad + i)] == s0.mem[wrap(ad + i)] by {
        let a = (ad + i) as u64;
        assert(wrap(ad + i) == a);
        assert(s0.mem.dom().contains(a));
        assert(!own(lay, a) && !xset(q.gs, s0, a));
        if q.may.contains((a, true)) { assert(!(lay.rsp <= a < crate::abi::high(lay))); }
    }
    crate::mem_run::lemma_le_same(s.mem, s0.mem, ad, 8);
    lemma_le_low(s.mem, ad, n as nat, 8);
    lemma_pows();
}

/// A read of `n` bytes at `ad`, if an argument word begins there.
#[verifier::spinoff_prover]
fn sym_arg(a: &mut Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, ad: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(ad), facts_in(old(a).ns@, fs@), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && reads_as(gs@, fs@, old(a).ns@, ad, n, final(a).ns@, t),
{
    let ghost a0 = *a;
    let u = simp(a, fs, ad, 32);
    let ghost a1 = *a;
    let c = resolve(a, u)?;
    let k = find_arg(gs, c)?;
    if !crate::ef_bare::no_x_x(gs) { return None; }
    let b = intern(a, Node::Var(V_ARG + k));
    let ghost a2 = *a;
    let t = low(a, n, b);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        let j = choose|j: int| 0 <= j < gs@.len() && (#[trigger] gs@[j]).len == RLen::Arg(k);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #![trigger pin(q, lay, s0), mem_rel(lay, s0, s)]
            pin(q, lay, s0) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && mem_rel(lay, s0, s) && same_off(q.gs, q.may, lay, s0, s.mem)
            implies mapped(s, val(a0.ns@, q, ad), n as nat) && le_bytes(s.mem, val(a0.ns@, q, ad), n as nat) == val(a.ns@, q, t) by {
            lemma_arg_read(q, lay, s0, s, j, k, n);
            assert(val(a1.ns@, q, u) == val(a0.ns@, q, ad));
            assert(val(a1.ns@, q, u) == wrap(q.vars[3] + c));
            assert(val(a2.ns@, q, b) == q.vars[V_ARG + k]);
            assert(val(a.ns@, q, t) == val(a2.ns@, q, b) as nat % bmod(n));
        }
    }
    Some(t)
}

/// A read of `n` bytes at `ad`, if they are a word of the image or an argument's.
pub fn sym_rom(a: &mut Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, ad: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(ad), facts_in(old(a).ns@, fs@), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && reads_as(gs@, fs@, old(a).ns@, ad, n, final(a).ns@, t),
{
    let n0 = a.ns.len();
    let ghost a0 = *a;
    if let Some(t) = sym_word(a, gs, fs, ad, n) { return Some(t); }
    crate::tv_case::back_to(a, n0, Ghost(a0));
    let ghost a1 = *a;
    if let Some(t) = sym_arg(a, gs, fs, ad, n) { return Some(t); }
    crate::tv_case::back_to(a, n0, Ghost(a1));
    crate::tv_step_tab::sym_tab(a, gs, fs, ad, n)
}

/// A read of `n` bytes at `ad`, if they are a word of the image.
#[verifier::spinoff_prover]
fn sym_word(a: &mut Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, ad: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(ad), facts_in(old(a).ns@, fs@), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && reads_as(gs@, fs@, old(a).ns@, ad, n, final(a).ns@, t),
{
    hide(op_val);
    let ghost a0 = *a;
    let u = simp(a, fs, ad, 32);
    let ghost a1 = *a;
    let c = off_base(a, u)?;
    let (v, rel) = find_rom(gs, c, n)?;
    let t = if rel {
        let b = intern(a, Node::Var(V_BASE));
        let ghost a2 = *a;
        let t = bin_c(a, Op::Add, b, v, FUEL);
        proof { lemma_ext_trans(a1, a2, *a); }
        t
    } else if n == 8 { konst(a, v) } else { konst(a, v % (mask_of(n) + 1)) };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == (if rel { wrap(q.vars[0] + v) } else { (v as nat % bmod(n)) as u64 }) by {
            if rel { reveal(op_val); } else { assert(n == 8 ==> v as nat % bmod(n) == v) by { assert(bmod(8) == 0x1_0000_0000_0000_0000); } }
        }
        lemma_sym_rom(gs@, fs@, a0, a1, *a, ad, u, c, v, rel, n, t);
    }
    Some(t)
}

/// JMP through a register or memory, from what the operand reads.
proof fn lemma_exec_jmpi(fs: u64, o: Opnd, s: MState, x: u64, rl: Seq<Leak>)
    requires s.gpr.len() == 16, read_opnd(s, o, Width::W8, s.rip) == Some((x, rl)),
    ensures ({
        let i = Instr::Jmp { t: Target::Ind(o) };
        exec_instr(fs, i, s) == Some((MState { rip: x, ..s }, rl)) && !doit(i) && data_operands(i, s) == seq![x]
    }),
{
    hide(read_opnd);
    assert(s.gpr.update(4, s.gpr[4]) =~= s.gpr);
}

/// `eff_at` under the regions and the facts, for a step whose operands leak, is the transfer contract.
#[verifier::spinoff_prover]
pub proof fn lemma_transfers_vt(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr, l: nat, v: Vec<usize>, ev: Seq<SL>, ls: Seq<SL>)
    requires
        ls == seq![SL::Pc(m0.pc), SL::Vt(v)] + ev,
        forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs && facts_ok(n0, q, fs) && #[trigger] pre(n0, q, lay, s0, m0, stk, s)
            ==> eff_at(n1, m1, i, l, Go::On, Some(v), ev, q, lay, s0, s),
    ensures crate::tv_step::transfers(gs, fs, n0, m0, n1, m1, stk, i, l, Go::On, ls),
{
    hide(exec_instr);
    hide(data_operands);
    hide(doit);
    hide(mrel);
    hide(rebased);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == gs && facts_ok(n0, q, fs) && #[trigger] msim(n0, q, lay, s0, m0, s) implies
        (crate::step::step_instr(lay.fs, rebased(lay.base, i), l, s) matches Some((s2, tr)) && tr == sl_vals(n1, q, ls)
            && crate::tv_step::stepped(n1, q, lay, s0, m1, Go::On, s2)) by {
        assert(pre(n0, q, lay, s0, m0, stk, s));
        let i2 = rebased(lay.base, i);
        let s1 = at_rip(s, wrap(s.rip + l));
        assert(eff_at(n1, m1, i, l, Go::On, Some(v), ev, q, lay, s0, s));
        let (s2, tr) = exec_instr(lay.fs, i2, s1)->Some_0;
        assert(q.vars[0] == lay.base) by { reveal(mrel); }
        assert(Seq::new(v@.len(), |k: int| val(n1, q, v@[k])) =~= vals(n1, q, v@));
        assert(sl_vals(n1, q, ls) =~= seq![Leak::Pc(s.rip)] + seq![Leak::Vt(data_operands(i2, s1))] + tr);
    }
}

/// **JMP through a register or memory**, to an address in the image that the facts of the path fix.
#[verifier::spinoff_prover]
pub fn sym_jmpi(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, o: Opnd, l: u64) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, stk, *final(m)) && sls_in(final(a).ns@, ls@) && go is On
            &&& crate::tv_step::transfers(gs@, fs@, old(a).ns@, *old(m), final(a).ns@, *final(m), stk, Instr::Jmp { t: Target::Ind(o) }, l as nat, go, ls@)
        },
{
    let ghost (a0, m0) = (*a, *m);
    let (t, ad) = if off_stack(a, stk, m, o) {
        match o {
            Opnd::Mem(mm) => match sym_rg_read(a, stk, gs, fs, m, mm, Width::W8, m.pc + l) { Some((t, ad)) => (t, Some(ad)), None => return None },
            _ => return None,
        }
    } else {
        match sym_read(a, stk, m, o, Width::W8) { Some(x) => x, None => return None }
    };
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
    let u = simp(a, fs, t, 32);
    let c = match off_base(a, u) { Some(c) => c, None => return None };
    let pc = m.pc;
    m.pc = c;
    let mut v: Vec<usize> = Vec::new();
    v.push(t);
    let ev = evs(ad, None, 8, Ghost(a.ns@));
    let ghost gev = ev@;
    let mut ls: Vec<SL> = Vec::new();
    ls.push(SL::Pc(pc));
    let ghost gv = v;
    ls.push(SL::Vt(v));
    let mut rest = ev;
    ls.append(&mut rest);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        lemma_rel_ext(a0, *a, stk, m0);
        assert(ls@ =~= seq![SL::Pc(pc), SL::Vt(gv)] + gev);
        assert(sls_in(a.ns@, ls@)) by {
            assert forall|k: int| 0 <= k < ls@.len() implies sl_in(a.ns@, #[trigger] ls@[k]) by { if k >= 2 { assert(ls@[k] == gev[k - 2]); } }
        }
        let i = Instr::Jmp { t: Target::Ind(o) };
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, Some(gv), gev, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_next(lay.base, m0.pc, l as nat);
            let x = val(a1.ns@, q, t);
            let rl = rd_ev(a1.ns@, q, ad, 8);
            assert(read_opnd(s1, o, Width::W8, s1.rip) == Some((x, rl))) by {
                if ad is Some { assert(rl =~= seq![Leak::Rd(val(a1.ns@, q, ad->Some_0), 8)]); }
            }
            assert(q.vars[0] == lay.base);
            assert(val(a.ns@, q, u) == x);
            assert(x == wrap(lay.base + c));
            lemma_exec_jmpi(lay.fs, o, s1, x, rl);
            let s2 = MState { rip: x, ..s1 };
            assert(rel(a.ns@, q, lay, s0, m0, stk, s1));
            lemma_rel_pc(a.ns@, q, lay, s0, m0, stk, s1, c);
            assert(rel(a.ns@, q, lay, s0, *m, stk, s2)) by { lemma_pre_rel_rip(a.ns@, q, lay, s0, *m, stk, s1, x); }
            assert(val(a.ns@, q, t) == x);
            assert(vals(a.ns@, q, gv@) =~= seq![x]);
            if let Some(r) = ad { lemma_ext_val(a1, *a, q, r); }
            assert(sl_vals(a.ns@, q, gev) =~= rl);
        }
        lemma_transfers_vt(gs@, fs@, a0.ns@, m0, a.ns@, *m, stk, i, l as nat, gv, gev, ls@);
    }
    Some((Go::On, ls))
}

/// `rip` is not in the relation.
proof fn lemma_pre_rel_rip(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState, rip: u64)
    requires rel(ns, q, lay, s0, m, stk, s),
    ensures rel(ns, q, lay, s0, m, stk, MState { rip, ..s }),
{
}

} // verus!
