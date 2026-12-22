//! What the steps of `tv_step_ext` share: an operand read from a register, an immediate, the stack frame or a region of
//! `gs`, and the contract of a step under the regions and the facts of the path.
use crate::abi::Layout;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr, step_instr};
use crate::tv_step::Go;
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, stepped, transfers};
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_cc::lemma_on;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_opnd::*;
use crate::tv_step_rg::{off_stack, sym_rg_read};
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `tv_step_base::eff` under the regions and the facts of the path, for a step that falls through. `vt`: the data
/// operands a form outside Intel's list leaks.
pub open spec fn eff_x(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr, l: nat,
    vt: Option<Vec<usize>>, ev: Seq<SL>) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs && facts_ok(n0, q, fs)
        && #[trigger] pre(n0, q, lay, s0, m0, stk, s) ==> eff_at(n1, m1, i, l, Go::On, vt, ev, q, lay, s0, s)
}

/// What a step of `tv_step_ext` promises: `kept` and `eff_x`.
pub open spec fn done_x(gs: Seq<Rg>, fs: Seq<Fact>, a0: Arena, m0: MS, a1: Arena, m1: MS, stk: u64, i: Instr, l: nat,
    vt: Option<Vec<usize>>, ev: Seq<SL>) -> bool {
    kept(a0, a1, stk, m1, Go::On, vt, ev) && eff_x(gs, fs, a0.ns@, m0, a1.ns@, m1, stk, i, l, vt, ev)
}

/// Facts hold over a longer arena.
pub proof fn lemma_facts_ext(a: Arena, b: Arena, fs: Seq<Fact>)
    requires ext(a, b), facts_in(a.ns@, fs),
    ensures facts_in(b.ns@, fs), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> facts_ok(b.ns@, q, fs),
{
    assert forall|k: int| 0 <= k < fs.len() implies (#[trigger] fs[k]).t < b.ns@.len() by { assert(a.has(fs[k].t)); }
    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) implies facts_ok(b.ns@, q, fs) by {
        assert forall|k: int| 0 <= k < fs.len() implies val(b.ns@, q, (#[trigger] fs[k]).t) == fs[k].v by {
            assert(a.has(fs[k].t));
            lemma_ext_val(a, b, q, fs[k].t);
        }
    }
}

/// Operand `o` at width `w`: `sym_read`, or a load from a region.
#[verifier::spinoff_prover]
pub fn sym_src(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, o: Opnd, w: Width) -> (r: Option<(usize, Option<usize>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, *m), facts_in(final(a).ns@, fs@),
        r matches Some((t, ad)) ==> final(a).has(t) && ad_in(final(a).ns@, ad) && (o is Mem <==> ad is Some)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
                #![trigger rel(old(a).ns@, q, lay, s0, *m, stk, s), read_opnd(s, o, w, next)]
                rel(old(a).ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@) ==> {
                    &&& read_opnd(s, o, w, next) == Some((val(final(a).ns@, q, t), rd_ev(final(a).ns@, q, ad, wn(w))))
                    &&& val(final(a).ns@, q, t) < wmod(w)
                },
{
    hide(mrel);
    let ghost a0 = *a;
    let r = if off_stack(a, stk, m, o) {
        match o {
            Opnd::Mem(mm) => if mm.rip { None } else { match sym_rg_read(a, stk, gs, fs, m, mm, w, 0) { Some((t, ad)) => Some((t, Some(ad))), None => None } },
            _ => None,
        }
    } else {
        sym_read(a, stk, m, o, w)
    };
    proof {
        lemma_rel_ext(a0, *a, stk, *m);
        lemma_facts_ext(a0, *a, fs@);
        if let Some((t, ad)) = r {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
                #![trigger rel(a0.ns@, q, lay, s0, *m, stk, s), read_opnd(s, o, w, next)]
                rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) implies {
                    &&& read_opnd(s, o, w, next) == Some((val(a.ns@, q, t), rd_ev(a.ns@, q, ad, wn(w))))
                    &&& val(a.ns@, q, t) < wmod(w)
                } by {
                lemma_read_bound(s, o, w, next);
            }
        }
    }
    r
}

/// The state after `l` bytes at `s`, before the effect.
pub open spec fn next_of(s: MState, l: u64) -> MState { at_rip(s, wrap(s.rip + l)) }

/// What `finish` promises of one state: writing `v`'s value succeeds, and if that write with the flags `f` that `fl` describes, after
/// the reads `rd` and `rd2`, is what `i` does, then the step holds.
pub open spec fn finished(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, n2: Seq<Node>, m2: MS, stk: u64, i: Instr, l: u64, dst: Opnd, w: Width,
    v: usize, fl: SFl, rd: Option<usize>, rd2: Option<usize>, vt: Option<Vec<usize>>, ev: Seq<SL>, q: Rho, lay: Layout, s0: MState, s: MState) -> bool {
    q.gs == gs && facts_ok(n0, q, fs) && pre(n0, q, lay, s0, m0, stk, s) ==> {
        let s1 = next_of(s, l);
        &&& rel(n1, q, lay, s0, m0, stk, s1)
        &&& write_opnd(s1, dst, w, val(n1, q, v), s1.rip) matches Some((s2, wl))
        &&& forall|f: Flags| {
                &&& #[trigger] fl_ok(n1, q, fl, f)
                &&& exec_instr(lay.fs, i, s1) == Some((MState { flags: f, ..s2 }, rd_ev(n1, q, rd, wn(w)) + rd_ev(n1, q, rd2, wn(w)) + wl))
                &&& doit(i) <==> vt is None
                &&& vt matches Some(t) ==> data_operands(i, s1) == vals(n1, q, t@)
            } ==> eff_at(n2, m2, i, l as nat, Go::On, vt, ev, q, lay, s0, s)
    }
}

proof fn lemma_vals_ext(a: Arena, b: Arena, q: Rho, xs: Seq<usize>)
    requires ext(a, b), ids_in(a.ns@, xs),
    ensures ids_in(b.ns@, xs), vals(b.ns@, q, xs) == vals(a.ns@, q, xs),
{
    lemma_ext(a, b);
    assert forall|i: int| 0 <= i < xs.len() implies val(b.ns@, q, #[trigger] xs[i]) == val(a.ns@, q, xs[i]) by { assert(a.has(xs[i])); }
    assert(vals(b.ns@, q, xs) =~= vals(a.ns@, q, xs));
}

/// The end of a step that writes `v` to `dst`, sets the flags to `fl` and goes on. `a0`: the arena at the step's start.
#[verifier::spinoff_prover]
pub fn finish(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, dst: Opnd, w: Width, v: usize, fl: SFl, rd: Option<usize>, rd2: Option<usize>, l: u64,
    Ghost(a0): Ghost<Arena>, Ghost(i): Ghost<Instr>, Ghost(vt): Ghost<Option<Vec<usize>>>) -> (r: Option<Vec<SL>>)
    requires
        old(a).wf(), ext(a0, *old(a)), ms_in(a0.ns@, stk, *old(m)), facts_in(a0.ns@, fs@), old(a).has(v), !(w is W16), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
        ad_in(old(a).ns@, rd), ad_in(old(a).ns@, rd2), vt matches Some(t) ==> ids_in(old(a).ns@, t@),
        forall|b: u64| #[trigger] rebased(b, i) == i,
    ensures
        r matches Some(ev) ==> kept(a0, *final(a), stk, *final(m), Go::On, vt, ev@)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] finished(gs@, fs@, a0.ns@, *old(m), old(a).ns@, final(a).ns@, *final(m), stk,
                i, l, dst, w, v, fl, rd, rd2, vt, ev@, q, lay, s0, s),
{
    hide(mrel);
    hide(write_opnd);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    hide(exec_instr);
    hide(doit);
    hide(data_operands);
    hide(rebased);
    hide(fl_ok);
    let ghost a1 = *a;
    let ghost m0 = *m;
    proof { lemma_rel_ext(a0, a1, stk, m0); lemma_facts_ext(a0, a1, fs@); }
    let wr = crate::tv_step_dst::sym_dst(a, stk, gs, fs, m, dst, w, v)?;
    let ghost m1 = *m;
    m.fl = fl;
    m.pc = m.pc + l;
    let n = wn_x(w);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        assert(ms_in(a.ns@, stk, *m)) by { assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len()); }
        if let Some(t) = vt { lemma_vals_ext(a1, *a, arbitrary(), t@); }
    }
    let ev = evs2(rd, rd2, wr, n, Ghost(a.ns@));
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] finished(gs@, fs@, a0.ns@, m0, a1.ns@, a.ns@, *m, stk,
            i, l, dst, w, v, fl, rd, rd2, vt, ev@, q, lay, s0, s) by {
            if q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && pre(a0.ns@, q, lay, s0, m0, stk, s) {
                let s1 = next_of(s, l);
                lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
                assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
                assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
                let z = val(a1.ns@, q, v);
                let out = write_opnd(s1, dst, w, z, s1.rip);
                assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                    && out->Some_0.1 == wr_ev(a.ns@, q, wr, n));
                let (s2, wl) = out->Some_0;
                let (r1, r2) = (rd_ev(a1.ns@, q, rd, n), rd_ev(a1.ns@, q, rd2, n));
                assert(rd_ev(a.ns@, q, rd, n) == r1 && rd_ev(a.ns@, q, rd2, n) == r2) by {
                    reveal(rd_ev);
                    if let Some(ad) = rd { assert(a1.has(ad)); }
                    if let Some(ad) = rd2 { assert(a1.has(ad)); }
                }
                if let Some(t) = vt { lemma_vals_ext(a1, *a, q, t@); }
                assert forall|f: Flags| {
                    &&& #[trigger] fl_ok(a1.ns@, q, fl, f)
                    &&& exec_instr(lay.fs, i, s1) == Some((MState { flags: f, ..s2 }, r1 + r2 + wl))
                    &&& doit(i) <==> vt is None
                    &&& vt matches Some(t) ==> data_operands(i, s1) == vals(a1.ns@, q, t@)
                } implies eff_at(a.ns@, *m, i, l as nat, Go::On, vt, ev@, q, lay, s0, s) by {
                    let s3 = MState { flags: f, ..s2 };
                    crate::tv_step_alu::lemma_fl_ext(a1, *a, q, fl, f);
                    lemma_set_flags(a.ns@, q, lay, s0, m1, stk, s2, fl, f);
                    lemma_on(a.ns@, MS { g: m1.g, fl, stk: m1.stk, pc: m1.pc, log: m1.log, x: m1.x, hs: m1.hs }, *m, stk, m0.pc, l, i, vt, ev@, q, lay, s0, s, s3);
                }
            }
        }
    }
    Some(ev)
}

/// A step's effect, with `Pc` and the data operands before its events, is the transfer contract.
#[verifier::spinoff_prover]
pub proof fn lemma_transfers_x(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr,
    l: nat, vt: Option<Vec<usize>>, ev: Seq<SL>, ls: Seq<SL>)
    requires
        eff_x(gs, fs, n0, m0, n1, m1, stk, i, l, vt, ev),
        ls == (match vt { Some(v) => seq![SL::Pc(m0.pc), SL::Vt(v)], None => seq![SL::Pc(m0.pc)] }) + ev,
    ensures transfers(gs, fs, n0, m0, n1, m1, stk, i, l, Go::On, ls),
{
    hide(exec_instr);
    hide(data_operands);
    hide(doit);
    hide(mrel);
    hide(rebased);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == gs && facts_ok(n0, q, fs)
        && #[trigger] msim(n0, q, lay, s0, m0, s) implies
        (step_instr(lay.fs, rebased(lay.base, i), l, s) matches Some((s2, tr)) && tr == sl_vals(n1, q, ls)
            && stepped(n1, q, lay, s0, m1, Go::On, s2)) by {
        assert(pre(n0, q, lay, s0, m0, stk, s));
        let i2 = rebased(lay.base, i);
        let s1 = at_rip(s, wrap(s.rip + l));
        assert(eff_at(n1, m1, i, l, Go::On, vt, ev, q, lay, s0, s));
        let (s2, tr) = exec_instr(lay.fs, i2, s1)->Some_0;
        assert(q.vars[0] == lay.base) by { reveal(mrel); }
        let head: Seq<Leak> = if doit(i2) { seq![Leak::Pc(s.rip)] } else { seq![Leak::Pc(s.rip), Leak::Vt(data_operands(i2, s1))] };
        assert(step_instr(lay.fs, i2, l, s) == Some((s2, head + tr))) by {
            assert(seq![Leak::Pc(s.rip)] + Seq::<Leak>::empty() =~= seq![Leak::Pc(s.rip)]);
        }
        assert(sl_vals(n1, q, ls) =~= head + tr) by {
            if let Some(v) = vt {
                assert(Seq::new(v@.len(), |k: int| val(n1, q, v@[k])) =~= vals(n1, q, v@));
            }
        }
    }
}

} // verus!
