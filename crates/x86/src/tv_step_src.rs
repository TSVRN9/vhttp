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
    forall|q: Rho, lay: Layout, s0: MState, s: MState| rgs_ok(gs, lay, s0) && facts_ok(n0, q, fs)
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
                rel(old(a).ns@, q, lay, s0, *m, stk, s) && rgs_ok(gs@, lay, s0) && facts_ok(old(a).ns@, q, fs@) ==> {
                    &&& read_opnd(s, o, w, next) == Some((val(final(a).ns@, q, t), rd_ev(final(a).ns@, q, ad, wn(w))))
                    &&& val(final(a).ns@, q, t) < wmod(w)
                },
{
    hide(rgs_ok);
    hide(mrel);
    let ghost a0 = *a;
    let r = if off_stack(a, stk, m, o) {
        match o {
            Opnd::Mem(mm) => match sym_rg_read(a, stk, gs, fs, m, mm, w) { Some((t, ad)) => Some((t, Some(ad))), None => None },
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
                rel(a0.ns@, q, lay, s0, *m, stk, s) && rgs_ok(gs@, lay, s0) && facts_ok(a0.ns@, q, fs@) implies {
                    &&& read_opnd(s, o, w, next) == Some((val(a.ns@, q, t), rd_ev(a.ns@, q, ad, wn(w))))
                    &&& val(a.ns@, q, t) < wmod(w)
                } by {
                lemma_read_bound(s, o, w, next);
            }
        }
    }
    r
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
    hide(rgs_ok);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && rgs_ok(gs, lay, s0) && facts_ok(n0, q, fs)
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
