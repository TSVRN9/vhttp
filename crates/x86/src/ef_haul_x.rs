//! **The check of a copy of variable length** (docs/x86/calls.md §3): `ef_bulk_seg`, decided. Nothing that a producer says of the cuts is trusted.
use crate::ef_act::{Fun, Tab};
use crate::ef_args::int_x;
use crate::ef_arrive::{joins_x, plain_x};
#[cfg(verus_keep_ghost)]
use crate::ef_arrive::entry_ids;
use crate::ef_block::{stmts_n_x, term_x, Reads};
use crate::ef_bulk_seg::*;
use crate::ef_callee::{callee, named, SV};
#[cfg(verus_keep_ghost)]
use crate::ef_callee::{call_args, lemma_svs_ext, svs_in};
use crate::ef_cans::rds_open;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::Mw;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
use crate::ef_dest_x::{entry_ids_x, ids_in_x};
use crate::ef_haul::*;
use crate::ef_join::one_val;
use crate::ef_leafs::scalars_x;
use crate::ef_left_x::comes_back_x;
use crate::ef_routine_x::passes_x;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Side;
#[cfg(verus_keep_ghost)]
use crate::ef_site::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::mem::MemFn;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_seg::{arena_clone, facts_clone};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::{ids_in, lemma_facts_ext};
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
use ctmir::mir::{BasicBlock, Body, CopyNonOverlapping, NonDivergingIntrinsic, Operand, Statement, StatementKind, TerminatorKind, Ty};
use ctmir::sem_eff_leaf::Leaf;
use ctmir::sem_eff_okx::x_rust_call;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use ctmir::sem_eff_xl::{x_leaf_of, x_ty_arg};
use ctmir::sem_eff_xv::x_call_ix;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, tidy};
use ctmir::sem_eff_idem::x_tidy;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_pointee, x_szal, Cx as Dump};
#[cfg(verus_keep_ghost)]
use crate::ef_end::oper_goes;
use vstd::prelude::*;

verus! {

/// The copy that the statements end with.
pub fn last_copy(ss: &Vec<Statement>) -> (r: Option<&CopyNonOverlapping>)
    ensures r matches Some(c) ==> ss@.len() > 0 && copy_of(ss@.last().kind) == Some(*c),
{
    if ss.len() == 0 { return None; }
    match &ss[ss.len() - 1].kind { StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => Some(c), _ => None }
}

/// The copy that a block ends in: its operands, the number `n` of the statements before it, and for a call the block `to` where it leads, the type that is copied and the local for the result.
pub struct Last<'a> { pub src: &'a Operand, pub dst: &'a Operand, pub count: &'a Operand, pub n: usize, pub by: Option<(usize, Ty, usize)>, pub cp: Ghost<CopyNonOverlapping>, pub call: Ghost<Option<Called>> }

pub open spec fn last_ok(m: MirCrate, bd: Body, k: BasicBlock, y: Last) -> bool {
    &&& y.cp@.src == *y.src && y.cp@.dst == *y.dst && y.cp@.count == *y.count
    &&& match y.by {
        None => y.call@ is None && k.statements@.len() > 0 && copy_of(k.statements@.last().kind) == Some(y.cp@) && y.n == k.statements@.len() - 1,
        Some((to, t, l)) => y.call@ matches Some(c) && c.to == to && c.d.local == l && y.n == k.statements@.len() && forall|h: Haul|
            h.bd == bd && h.k == k && h.cp == y.cp@ && h.t == t && szal(m, t) == Some((h.z, h.al)) && h.n == y.n && h.rest == (TerminatorKind::Goto { target: to }) && h.z % 8 == 0 && h.al % 8 == 0 ==> #[trigger] copies_by(m, h, c),
    }
}

/// The copy as the block's last statement, or as its call of `ptr::copy`.
pub fn ends_in<'a>(c: &Dump, bd: &Body, k: &'a BasicBlock) -> (r: Option<Last<'a>>)
    requires cx_ok(*c),
    ensures r matches Some(y) ==> last_ok(*c.m, *bd, *k, y),
{
    if let Some(p) = last_copy(&k.statements) {
        return Some(Last { src: &p.src, dst: &p.dst, count: &p.count, n: k.statements.len() - 1, by: None, cp: Ghost(*p), call: Ghost(None) });
    }
    match &k.terminator.kind {
        TerminatorKind::Call { func, args, destination, target: Some(to), .. } => {
            let ft = named(c, func)?;
            let j = callee(c, ft)?;
            match x_leaf_of(&c.m.insts[j]) { Some(Leaf::Copy) => {}, _ => return None }
            if x_rust_call(&c.m.insts[j]) || args.len() != 3 || destination.projection.len() != 0 || destination.local >= bd.locals.len() { return None; }
            let i = x_call_ix(c, ft)?;
            let t = x_ty_arg(Some(&c.m.calls[i].args))?;
            match x_szal(c, bd.locals[destination.local].ty) { Some((0, 1)) => {}, _ => return None }
            let ghost cp = CopyNonOverlapping { src: args@[0], dst: args@[1], count: args@[2] };
            let ghost g = call_args(*c.m, ft);
            let ghost q = Called { f: *func, ft, j: j as nat, g, d: *destination, to: *to };
            proof {
                assert(names(*c.m, *func, ft));
                assert(goes_to(*c.m, ft, j as nat, g));
                assert forall|h: Haul| h.bd == *bd && h.k == *k && h.cp == cp && h.t == t && szal(*c.m, t) == Some((h.z, h.al)) && h.n == k.statements@.len() && h.rest == (TerminatorKind::Goto { target: *to })
                    && h.z % 8 == 0 && h.al % 8 == 0 implies #[trigger] copies_by(*c.m, h, q) by {
                    assert(three(h.cp) =~= args@);
                }
            }
            Some(Last { src: &args[0], dst: &args[1], count: &args[2], n: k.statements.len(), by: Some((*to, t, destination.local)), cp: Ghost(cp), call: Ghost(Some(q)) })
        },
        _ => None,
    }
}

/// The three operands on terms.
pub fn three_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, src: &Operand, dst: &Operand, count: &Operand, Ghost(k): Ghost<CopyNonOverlapping>) -> (r: Option<(Vec<Fact>, Vec<SV>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), k.src == *src, k.dst == *dst, k.count == *count,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, vs)) ==> facts_in(final(a).ns@, f1@) && svs_in(final(a).ns@, vs@) && vs@.len() == 3
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] opers_goes(w, *bd, three(k), 3, old(a).ns@, fs@, *st, final(a).ns@, f1@, vs@),
{
    let ghost (a0, ds) = (*a, three(k));
    let mut f = facts_clone(fs);
    let mut vs: Vec<SV> = Vec::new();
    let mut i: usize = 0;
    proof {
        crate::tv_mt::lemma_ext_refl(*a);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] opers_goes(w, *bd, ds, 0, a0.ns@, fs@, *st, a.ns@, f@, vs@) by { assert(vs@ =~= seq![]); lemma_opers_none(w, *bd, ds, a0.ns@, fs@, *st); }
    }
    while i < 3
        invariant
            i <= 3, ds == three(k), k.src == *src, k.dst == *dst, k.count == *count, a.wf(), a0 == *old(a), ext(a0, *a), cx_ok(*c), rd.ok(*c), facts_in(a.ns@, f@), st_in(a0.ns@, *st), svs_in(a.ns@, vs@), vs@.len() == i,
            forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] opers_goes(w, *bd, ds, i as nat, a0.ns@, fs@, *st, a.ns@, f@, vs@),
        decreases 3 - i,
    {
        let ghost (a1, f1, v1) = (*a, f@, vs@);
        proof { crate::ef_block::lemma_st_in(a0, a1, *st); }
        let x = if i == 0 { src } else if i == 1 { dst } else { count };
        proof { assert(ds[i as int] == *x); }
        let r = rd.oper_x(a, c, bd, &f, st, x);
        proof { lemma_ext_trans(a0, a1, *a); }
        let (f2, sv) = r?;
        let ghost s = sv;
        proof { lemma_svs_ext(a1, *a, v1); }
        vs.push(sv);
        f = f2;
        proof {
            assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] opers_goes(w, *bd, ds, (i + 1) as nat, a0.ns@, fs@, *st, a.ns@, f@, vs@) by {
                assert(opers_goes(w, *bd, ds, i as nat, a0.ns@, fs@, *st, a1.ns@, f1, v1));
                assert(oper_goes(w, *bd, ds[i as int], a1.ns@, f1, *st, a.ns@, f@, s));
                lemma_opers_more(w, *bd, ds, i as nat, a0.ns@, fs@, *st, a1, f1, v1, *a, f@, s);
            }
        }
        i += 1;
    }
    Some((f, vs))
}

/// `sized` decided.
pub fn sized_x(a: &mut Arena, fs: &Vec<Fact>, x: &SV, z: usize, y: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), old(a).has(y), crate::ef_val::cks_in(old(a).ns@, x.cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> sized(old(a).ns@, fs@, *x, z as nat, y),
{
    let ghost a0 = *a;
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    let t = match int_x(x, 8) { Some(t) => t, None => return false };
    proof { assert(crate::ef_val::ck_in(a.ns@, x.cs@[0])); }
    let u = bin_c(a, Op::Mul, t, z as u64, 8);
    proof { lemma_facts_ext(a0, *a, fs@); lemma_ext(a0, *a); }
    let r = one_val(a, fs, u, y);
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, y) == wrap(val(a0.ns@, q, t) * z) by {
                assert(facts_ok(a.ns@, q, fs@));
                assert(val(a.ns@, q, u) == op_val(Op::Mul, val(a0.ns@, q, t), z as u64));
                reveal(op_val);
            }
            assert(scaled(a0.ns@, fs@, t, z as nat, y));
        }
    }
    r
}

/// A copy of variable length in the code of `funs[c0.f]`: the cut at the routine's entry, `k` above which the piece's return address is; the cut `c1` after the return, with MIR after the copy in its
/// block, and there the nodes `bs` of the entry's variables; the number of the cut that MIR and the machine then come to, and what that one's variables and private objects are at `c1`. Nothing of it is
/// trusted.
pub struct Hc { pub k: u64, pub c0: Stop, pub c1: Stop, pub bs: Vec<usize>, pub ids: Vec<usize>, pub ps: Vec<usize>, pub to: usize }

/// **From the cut after the copy the terminator leads to `c2`.**
pub fn homes_x<R: Reads>(Ghost(t): Ghost<Tab>, u: &Fun, rd: &R, c: &Dump, bd: &Body, k: &TerminatorKind, c1: &Stop, c2: &Stop, bs: &Vec<usize>, ids: &Vec<usize>, ps: &Vec<usize>) -> (r: Option<Ghost<Trip>>)
    requires
        cx_ok(*c), fit(*c.m), rd.ok(*c), c1.f < t.funs.len(), t.funs[c1.f as int] == *u, c1.a.wf(), st_in(c1.a.ns@, c1.st), facts_in(c1.a.ns@, c1.facts@), ms_in(c1.a.ns@, u.g.stk, c1.m),
        crate::ef_cans::rds_in(c1.a.ns@, c1.cans@),
    ensures r matches Some(z) ==> z@.f is Memcpy && z@.c1 == *c1 && z@.c2 == *c2 && forall|w: Side, h: Haul| w.m == *c.m && rd.sees(*c, w) && h.bd == *bd && h.rest == *k ==> #[trigger] homes(w, t, h, z@),
{
    if c2.f != c1.f || !plain_x(&c2.a) { return None; }
    let mut a = arena_clone(&c1.a);
    let ghost a1 = a;
    proof { crate::tv_mt::lemma_ext_refl(a1); }
    let fs = rds_open(Ghost(c1.a), &c1.cans, &mut a, &c1.facts);
    let ghost a3 = a;
    proof { crate::ef_block::lemma_st_in(c1.a, a3, c1.st); }
    let (ws, die) = term_x(rd, &mut a, c, bd, &fs, &c1.st, k)?;
    if die || ws.len() != 1 { return None; }
    let ghost a4 = a;
    let y = &ws[0];
    if !entry_ids_x(&a, bs) || !ids_in_x(&a, ids) { return None; }
    proof {
        lemma_ext_trans(c1.a, a3, a4);
        crate::tv_cut::lemma_ms_ext(c1.a, a4, u.g.stk, c1.m);
    }
    if !joins_x(Ghost(t), u, c2, bs, &mut a, &y.facts, Ghost(u.g.stk), &c1.m, &y.st, ids, ps) { return None; }
    let ghost z = Trip { f: MemFn::Memcpy, c0: *c1, c1: *c1, c2: *c2, k: 0, ids: seq![], ps: seq![], a3, fs: fs@, a4, y: *y, ids2: ids@, ps2: ps@ };
    proof {
        assert forall|w: Side, h: Haul| w.m == *c.m && rd.sees(*c, w) && h.bd == *bd && h.rest == *k implies #[trigger] homes(w, t, h, z) by {
            assert(ws@ =~= seq![*y]);
            assert(term_goes(w, *bd, *k, a3.ns@, fs@, c1.st, a4.ns@, ws@, die));
        }
    }
    Some(Ghost(z))
}

/// **The check.** `a`, `fs`, `m`, `st`: the node where the machine is at the routine and MIR before its copy, with the operands `vs`; `z`: the size of the copied type.
pub fn haul_x<R: Reads>(Ghost(t): Ghost<Tab>, u: &Fun, rd: &R, c: &Dump, a: &Arena, fs: &Vec<Fact>, m: &MS, st: &SSt, bs: &Vec<usize>, vs: &Vec<SV>, z: usize, Ghost(h): Ghost<Haul>, bd: &Body, k: &TerminatorKind, y: &Hc,
    ids: &Vec<usize>, ps: &Vec<usize>, c2: &Stop) -> (r: Option<Ghost<Trip>>)
    requires
        cx_ok(*c), fit(*c.m), rd.ok(*c), y.c0.f < t.funs.len(), t.funs[y.c0.f as int] == *u, a.wf(), facts_in(a.ns@, fs@), ms_in(a.ns@, u.g.stk, *m), st_in(a.ns@, *st), entry_ids(a.ns@, bs@), ids_in(a.ns@, ids@),
        svs_in(a.ns@, vs@), vs@.len() == 3, y.c0.a.wf(), facts_in(y.c0.a.ns@, y.c0.facts@), crate::ef_cans::rds_in(y.c0.a.ns@, y.c0.cans@), ms_in(y.c0.a.ns@, u.g.stk, y.c0.m), st_in(y.c0.a.ns@, y.c0.st),
        y.c1.a.wf(), facts_in(y.c1.a.ns@, y.c1.facts@), crate::ef_cans::rds_in(y.c1.a.ns@, y.c1.cans@), ms_in(y.c1.a.ns@, u.g.stk, y.c1.m), st_in(y.c1.a.ns@, y.c1.st),
        h.bd == *bd, h.rest == *k, has_dest(h, *st), h.z == z, pointed(*c.m, h, vs@[0].ty),
    ensures r matches Some(x) ==> x@.c0 == y.c0 && x@.c2 == *c2 && x@.f is Memcpy && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] hauled(w, t, h, a.ns@, fs@, *m, *st, vs@, x@),
{
    if y.k % 16 != 0 || y.c1.f != y.c0.f || u.still || u.keeps || crate::ef_olds::has_old_x(&y.c1.cans) || crate::ef_olds::has_held_x(&y.c1.cans) || !plain_x(&y.c0.a) { return None; }
    let mut a1 = arena_clone(a);
    proof { assert(crate::ef_val::cks_in(a.ns@, vs@[0].cs@) && crate::ef_val::cks_in(a.ns@, vs@[1].cs@) && crate::ef_val::cks_in(a.ns@, vs@[2].cs@)); }
    if !passes_x(a, fs, &vs[0], true, m.g[6]) || !passes_x(a, fs, &vs[1], true, m.g[7]) || !sized_x(&mut a1, fs, &vs[2], z, m.g[2]) { return None; }
    let mut a2 = arena_clone(a);
    if !joins_x(Ghost(t), u, &y.c0, bs, &mut a2, fs, Ghost(u.g.stk), m, st, ids, ps) { return None; }
    if !comes_back_x(Ghost(t), u, &y.c0, &y.c1, y.k, 0, Ghost(u.g.stk)) { return None; }
    let q = homes_x(Ghost(t), u, rd, c, bd, k, &y.c1, c2, &y.bs, &y.ids, &y.ps)?;
    let ghost x = Trip { c0: y.c0, k: y.k, ids: ids@, ps: ps@, ..q@ };
    proof { assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] hauled(w, t, h, a.ns@, fs@, *m, *st, vs@, x) by { assert(homes(w, t, h, q@)); } }
    Some(Ghost(x))
}

} // verus!
