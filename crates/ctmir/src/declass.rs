//! The report's declassify lines (CTMIR-A2, docs/rca/2026-12-18-ct-declassify-sites.md): one `declassify <path> bb<k>`
//! line per declassify call site of the lowered closure, proved to be every site a run of the root can reach
//! (`pipeline::declass_listed`) and each a real site (`pipeline::declass_site`).
use crate::lower::FnInfo;
use crate::mir::*;
use crate::pipeline::{cat, info, kind_ok};
#[cfg(verus_keep_ghost)]
use crate::pipeline::{acc_ok, declass_at, declass_closed, declass_line, declass_listed, declass_site, lemma_acc_mono, lemma_sub_push, line_ok};
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
use crate::text::{dec, has_nl, put};
#[allow(unused_imports)]
use ctcore::syntax as c;
use vstd::prelude::*;

verus! {

/// A core terminator that calls the `Declassify` intrinsic.
pub open spec fn is_decl_term(t: c::Term) -> bool { t is Call && t->Call_0 is Intr && t->Call_0->Intr_0 is Declassify }

/// A leaf's intrinsic is `Declassify` exactly when the policy names its key a declassify shim.
proof fn lemma_intr_declass(m: MirCrate, cp: CallPolicy, key: Seq<u8>, g: GenericArgs)
    ensures (intr_of(m, cp, key, g) == Some(c::Intrinsic::Declassify)) == cp.declassify.contains(key),
{
}

/// Core block `bb` of fn `g` calls `Declassify` exactly when it is a reached block whose MIR terminator is a declassify
/// call site.
proof fn lemma_declass_core(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, rs: Seq<Seq<bool>>,
    g: int, bb: int)
    requires lowers_rs(m, pol, root, p, infos, rs), 0 <= g < infos.len(), 0 <= bb < p.fns@[g].blocks@.len(),
    ensures ({
        let j = infos[g].inst as nat;
        &&& inst_body(m, j) is Some
        &&& inst_body(m, j)->Some_0.blocks@.len() == p.fns@[g].blocks@.len() && rs[g].len() == p.fns@[g].blocks@.len()
        &&& is_decl_term(p.fns@[g].blocks@[bb].term) ==> rs[g][bb] && declass_at(m, pol, inst_body(m, j)->Some_0, bb as nat)
        &&& rs[g][bb] && declass_at(m, pol, inst_body(m, j)->Some_0, bb as nat) ==> is_decl_term(p.fns@[g].blocks@[bb].term)
    }),
{
    let ord = ords(infos);
    let j = infos[g].inst as nat;
    assert(lowers_body(m, pol, ord, j, p.fns@[g], rs[g]));
    let b = inst_body(m, j)->Some_0;
    let cb = p.fns@[g];
    let nloc = b.locals@.len();
    let ncore = cb.locals@.len();
    assert(block_rel(m, pol, ord, b, nloc, ncore, rs[g], b.blocks@[bb], cb.blocks@[bb], rs[g][bb]));
    if rs[g][bb] {
        let blk = b.blocks@[bb];
        let cblk = cb.blocks@[bb];
        let ss = blk.statements@;
        let cs = cblk.stmts@;
        let pre = cs.subrange(soff(m, ss, ss.len()) as int, cs.len() as int);
        assert(lowers_term(m, pol, ord, b, nloc, ncore, blk.terminator.kind, pre, cblk.term));
        let base = choose|base: nat| tmps_in(base, pre.len(), nloc, ncore)
            && #[trigger] lowers_term_at(m, pol, ord, b, nloc, ncore, blk.terminator.kind, pre, cblk.term, base);
        match blk.terminator.kind {
            TerminatorKind::Call { func, args, destination, target, unwind: _ } => {
                if let Some(tb) = target {
                    assert(lowers_call(m, pol, ord, b, func, args@, destination, tb, pre, base, cblk.term));
                    let (j2, g2) = callee_of(m, func)->Some_0;
                    lemma_intr_declass(m, cpol(pol), m.insts@[j2 as int].key@, g2);
                }
            },
            TerminatorKind::Drop { place, target, unwind: _ } => {
                assert(lowers_drop(m, ord, b, nloc, ncore, place, target, pre, cblk.term));
            },
            _ => {},
        }
    }
}

/// The program's `Declassify` calls, each with its line in `lines`, make `declass_listed` hold for the root: the
/// closure is the program's instances, each with its reached blocks.
pub proof fn lemma_declass_listed(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, lines: Seq<Seq<u8>>)
    requires lowers(m, pol, root, p, infos),
        forall|g: int, bb: int| 0 <= g < infos.len() && 0 <= bb < p.fns@[g].blocks@.len() && #[trigger] is_decl_term(p.fns@[g].blocks@[bb].term)
            ==> lines.contains(declass_line(infos[g].path@, bb as nat)),
    ensures infos.len() >= 1 && declass_listed(m, pol, infos[0].inst as nat, lines),
{
    let rs = choose|rs: Seq<Seq<bool>>| lowers_rs(m, pol, root, p, infos, rs);
    let ord = ords(infos);
    let s = ord_set(ord);
    let gof = |j: nat| choose|g: int| 0 <= g < infos.len() && infos[g].inst as nat == j;
    let rsf = |j: nat| marks(rs[gof(j)]);
    assert forall|j: nat| #[trigger] s.contains(j) implies inst_body(m, j) matches Some(b) && rsf(j).contains(0)
        && forall|bb: nat| #[trigger] rsf(j).contains(bb)
            ==> bb < b.blocks@.len() && succs_in(b.blocks@[bb as int].terminator.kind, rsf(j))
                && callees_in(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, s)
                && (declass_at(m, pol, b, bb) ==> lines.contains(declass_line(fn_path(m, j), bb))) by {
        let w = ord.map_values(|x: usize| x as nat);
        w.to_set_ensures();
        let k = choose|k: int| 0 <= k < w.len() && w[k] == j;
        assert(infos[k].inst as nat == j);
        let g = gof(j);
        assert(0 <= g < infos.len() && infos[g].inst as nat == j);
        assert(lowers_body(m, pol, ord, j, p.fns@[g], rs[g]));
        assert(info_ok(m, infos[g], g));
        let b = inst_body(m, j)->Some_0;
        crate::lower_fn::lemma_marks(rs[g], 0);
        assert forall|bb: nat| #[trigger] rsf(j).contains(bb)
            implies bb < b.blocks@.len() && succs_in(b.blocks@[bb as int].terminator.kind, rsf(j))
                && callees_in(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, s)
                && (declass_at(m, pol, b, bb) ==> lines.contains(declass_line(fn_path(m, j), bb))) by {
            crate::lower_fn::lemma_marks(rs[g], bb);
            let cb = p.fns@[g];
            assert(block_rel(m, pol, ord, b, b.locals@.len(), cb.locals@.len(), rs[g], b.blocks@[bb as int], cb.blocks@[bb as int], rs[g][bb as int]));
            lemma_declass_core(m, pol, root, p, infos, rs, g, bb as int);
        }
    }
    assert(declass_closed(m, pol, s, rsf, lines));
    crate::lower_term::lemma_ord_set(ord, 0, infos[0].inst as nat);
}

/// Adds, per `Declassify` call of the lowered program `p` (fn `g`, block `k`), the informational `site <path> bb<k>
/// <file>:<line>` and the line `declassify <path> bb<k>`.
#[verifier::spinoff_prover]
pub fn push_declass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(root): Ghost<Seq<u8>>, p: &c::Program,
    infos: &Vec<FnInfo>, acc: &mut Vec<Vec<u8>>) -> (res: Result<(), Vec<u8>>)
    requires lowers(m, pol, root, *p, infos@), acc_ok(m, pol, old(acc)@),
    ensures res is Ok ==> acc_ok(m, pol, final(acc)@)
        && (forall|y: Seq<u8>| views(old(acc)@).contains(y) ==> views(final(acc)@).contains(y))
        && forall|g: int, bb: int| 0 <= g < infos@.len() && 0 <= bb < p.fns@[g].blocks@.len() && #[trigger] is_decl_term(p.fns@[g].blocks@[bb].term)
            ==> views(final(acc)@).contains(declass_line(infos@[g].path@, bb as nat)),
{
    let ghost rs = choose|rs: Seq<Seq<bool>>| lowers_rs(m, pol, root, *p, infos@, rs);
    let ghost a0 = acc@;
    let mut g: usize = 0;
    while g < p.fns.len()
        invariant lowers_rs(m, pol, root, *p, infos@, rs), p.fns@.len() == infos@.len(), g <= p.fns@.len(), acc_ok(m, pol, acc@),
            forall|y: Seq<u8>| views(a0).contains(y) ==> views(acc@).contains(y),
            forall|g2: int, bb: int| 0 <= g2 < g && 0 <= bb < p.fns@[g2].blocks@.len() && #[trigger] is_decl_term(p.fns@[g2].blocks@[bb].term)
                ==> views(acc@).contains(declass_line(infos@[g2].path@, bb as nat)),
        decreases p.fns.len() - g,
    {
        let mut bb: usize = 0;
        while bb < p.fns[g].blocks.len()
            invariant lowers_rs(m, pol, root, *p, infos@, rs), p.fns@.len() == infos@.len(), g < p.fns@.len(), bb <= p.fns@[g as int].blocks@.len(),
                acc_ok(m, pol, acc@),
                forall|y: Seq<u8>| views(a0).contains(y) ==> views(acc@).contains(y),
                forall|g2: int, b2: int| 0 <= g2 < g && 0 <= b2 < p.fns@[g2].blocks@.len() && #[trigger] is_decl_term(p.fns@[g2].blocks@[b2].term)
                    ==> views(acc@).contains(declass_line(infos@[g2].path@, b2 as nat)),
                forall|b2: int| 0 <= b2 < bb && #[trigger] is_decl_term(p.fns@[g as int].blocks@[b2].term)
                    ==> views(acc@).contains(declass_line(infos@[g as int].path@, b2 as nat)),
            decreases p.fns@[g as int].blocks@.len() - bb,
        {
            if matches!(&p.fns[g].blocks[bb].term, c::Term::Call(c::Callee::Intr(c::Intrinsic::Declassify), _, _, _)) {
                proof { lemma_declass_core(m, pol, root, *p, infos@, rs, g as int, bb as int); }
                let path = &infos[g].path;
                let d = dec(bb as u64);
                if bb < infos[g].block_sites.len() {
                    let mut t = Vec::new();
                    put(&mut t, b"site ");
                    put(&mut t, path.as_slice());
                    put(&mut t, b" bb");
                    put(&mut t, d.as_slice());
                    put(&mut t, b" ");
                    put(&mut t, infos[g].block_sites[bb].as_slice());
                    info(Ghost(m), Ghost(pol), acc, t.as_slice())?;
                }
                let mut l = Vec::new();
                put(&mut l, b"declassify ");
                put(&mut l, path.as_slice());
                put(&mut l, b" bb");
                put(&mut l, d.as_slice());
                l.push(10u8);
                if has_nl(crate::policy::sub(l.as_slice(), 0, l.len() - 1).as_slice()) || !kind_ok(&l)
                    || starts_pub(&l, b"root ") || starts_pub(&l, b"bounded ") || starts_pub(&l, b"pass ") || starts_pub(&l, b"cost-rel ") {
                    return Err(cat(b"a declassify line holds a newline or looks like a claim: ", path.as_slice()));
                }
                proof {
                    let ghost j = infos@[g as int].inst as nat;
                    assert(info_ok(m, infos@[g as int], g as int));
                    assert(l@ =~= declass_line(infos@[g as int].path@, bb as nat));
                    assert(declass_site(m, pol, j, bb as nat, l@));
                    assert(l@.drop_last() =~= l@.subrange(0, l@.len() - 1));
                    assert(line_ok(m, pol, l@, views(acc@.push(l))));
                    lemma_acc_mono(m, pol, acc@, l);
                    lemma_sub_push(acc@, l);
                }
                acc.push(l);
            }
            bb += 1;
        }
        proof {
            assert forall|g2: int, b2: int| 0 <= g2 < g + 1 && 0 <= b2 < p.fns@[g2].blocks@.len() && #[trigger] is_decl_term(p.fns@[g2].blocks@[b2].term)
                implies views(acc@).contains(declass_line(infos@[g2].path@, b2 as nat)) by {
                if g2 == g {
                    assert(is_decl_term(p.fns@[g as int].blocks@[b2].term));
                }
            }
        }
        g += 1;
    }
    Ok(())
}

/// No `declassify` line of `ls` occurs twice (`pipeline::decl_once`).
pub fn decl_once_exec(ls: &Vec<Vec<u8>>) -> (r: bool)
    ensures r ==> crate::pipeline::decl_once(views(ls@)),
{
    let mut k1: usize = 0;
    while k1 < ls.len()
        invariant k1 <= ls@.len(),
            forall|a: int, b: int| #![trigger views(ls@)[a], views(ls@)[b]] 0 <= a < k1 && 0 <= b < ls@.len() && a != b
                && starts(views(ls@)[a], b"declassify "@) ==> views(ls@)[a] != views(ls@)[b],
        decreases ls.len() - k1,
    {
        if starts_pub(&ls[k1], b"declassify ") {
            let mut k2: usize = 0;
            while k2 < ls.len()
                invariant k1 < ls@.len(), k2 <= ls@.len(), starts(ls@[k1 as int]@, b"declassify "@),
                    forall|a: int, b: int| #![trigger views(ls@)[a], views(ls@)[b]] 0 <= a < k1 && 0 <= b < ls@.len() && a != b
                        && starts(views(ls@)[a], b"declassify "@) ==> views(ls@)[a] != views(ls@)[b],
                    forall|b: int| 0 <= b < k2 && b != k1 ==> #[trigger] views(ls@)[b] != ls@[k1 as int]@,
                decreases ls.len() - k2,
            {
                if k2 != k1 && crate::json::bytes_eq(ls[k1].as_slice(), ls[k2].as_slice()) { return false; }
                k2 += 1;
            }
        }
        k1 += 1;
    }
    true
}

} // verus!
