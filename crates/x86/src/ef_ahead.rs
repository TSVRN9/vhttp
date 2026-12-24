//! **What MIR's block will read, known before it runs** (docs/x86/calls.md §2.4a). LLVM moves a read before a call or a return that MIR does in the same block, and MIR takes such a block
//! only together with the machine's call or `ret`. The facts that a statement leaves are about the valuation at the start of the piece, so they hold already where the
//! block begins, or MIR's run has undefined behaviour from there. `ahead_x` takes them from the statements of the block that `st` is at, as many as there are terms for;
//! MIR stays where it is.
use crate::ef_block::{here_x, stmt_x, Reads};
use crate::ef_end::st_copy;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_led::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::We;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{MirCrate, Statement};
use ctmir::mir::{BasicBlock, Body};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::fit;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{step, stmts};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use crate::ef_end::lemma_mir_like;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::MS;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::ms_in;
use vstd::prelude::*;

verus! {

/// MIR's next step from `p` is undefined.
pub open spec fn breaks(w: Side, p: Pt) -> bool { exists|ch1: Ch, r: Er| ch_le(p.ch, ch1) && r is Ub && #[trigger] ends(w, ch1, p.c, St::Halt(EOut::Stop(r, p.c.io))) }

/// Where `f0` holds and MIR is as `st` says, `f1` holds too, or MIR's next step is undefined.
#[verifier::opaque]
pub open spec fn ahead(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> facts_ok(n1, b.q, f1) || breaks(w, p)
}

/// Statements that come to an end stop the block there.
proof fn lemma_stopped(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, n: nat, k: nat)
    requires stmts(m, e, bd, mem, fr, ss, n) is Err, n <= k <= ss.len(),
    ensures stmts(m, e, bd, mem, fr, ss, k) == stmts(m, e, bd, mem, fr, ss, n),
    decreases k,
{
    if k > n { lemma_stopped(m, e, bd, mem, fr, ss, n, (k - 1) as nat); }
}

/// An undefined statement makes the step undefined.
proof fn lemma_breaks(w: Side, bd: Body, k: BasicBlock, n: nat, p: Pt, ch1: Ch, x: Er)
    requires
        p.c.stk.len() > 0, ({ let f = p.c.stk.last(); f.inst < w.m.insts@.len() && w.m.insts@[f.inst as int].body == Some(bd) && f.bb < bd.blocks@.len() && bd.blocks@[f.bb as int] == k }),
        n <= k.statements@.len(), ch_le(p.ch, ch1), x is Ub, forall|e: EEnv| #[trigger] under(w, e, ch1) ==> stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), k.statements@, n) == Err::<(Mem, EFr), Er>(x),
    ensures breaks(w, p),
{
    let ss = k.statements@;
    assert forall|f: Nums| #[trigger] agrees(f, ch1) implies step(w.m, spot(w.fx, ch1, f), p.c) == St::Halt(EOut::Stop(x, p.c.io)) by {
        let e = spot(w.fx, ch1, f);
        lemma_ch_refl(ch1);
        assert(under(w, e, ch1));
        lemma_stopped(w.m, e, bd, p.c.mem, p.c.stk.last(), ss, n, ss.len());
        ctmir::sem_eff_jump::lemma_step(w.m, e, p.c, bd);
    }
    assert(ends(w, ch1, p.c, St::Halt(EOut::Stop(x, p.c.io))));
}

/// What the first `n` statements of the block leave holds before them.
proof fn lemma_ahead(w: Side, bd: Body, k: BasicBlock, n: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt)
    requires at_block(w, st, bd, k), n <= k.statements@.len(), stmts_go(w, bd, k.statements@, n, n0, f0, st, n1, f1, st1),
    ensures ahead(w, n0, f0, st, n1, f1),
{
    let ss = k.statements@;
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies facts_ok(n1, b.q, f1) || breaks(w, p) by {
        assert(exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, ss, n), n1, f1, st1, b, p, ch1, v1, o)) by { reveal(stmts_go); }
        let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, ss, n), n1, f1, st1, b, p, ch1, v1, o);
        assert(fr_ok(v, n0, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)]));
        if let Err(x) = o {
            let r0 = ran(w, bd, p, ss, n);
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), ss, n) == Err::<(Mem, EFr), Er>(x) by { assert(r0(e) == o); }
            lemma_breaks(w, bd, k, n, p, ch1, x);
        }
    }
    reveal(ahead);
}

/// The facts that the statements from the `i`th on leave, up to one without terms.
fn from_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, k: &BasicBlock, i: usize, f: Vec<Fact>, s: SSt, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>, Ghost(g0): Ghost<SSt>) -> (r: Vec<Fact>)
    requires
        old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, f@), st_in(old(a).ns@, s), i <= k.statements@.len(),
        forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> at_block(w, g0, *bd, *k) && #[trigger] stmts_go(w, *bd, k.statements@, i as nat, n0, f0, g0, old(a).ns@, f@, s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] ahead(w, n0, f0, g0, final(a).ns@, r@),
    decreases k.statements.len() - i,
{
    let ghost (a1, f1, s1) = (*a, f@, s);
    proof {
        lemma_ext_refl(a1);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] ahead(w, n0, f0, g0, a1.ns@, f1) by {
            assert(stmts_go(w, *bd, k.statements@, i as nat, n0, f0, g0, a1.ns@, f1, s1));
            lemma_ahead(w, *bd, *k, i as nat, n0, f0, g0, a1.ns@, f1, s1);
        }
    }
    if i >= k.statements.len() { return f; }
    match stmt_x(rd, a, c, bd, &f, s, &k.statements[i].kind) {
        None => {
            proof {
                lemma_facts_ext(a1, *a, f1);
                assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] ahead(w, n0, f0, g0, a.ns@, f1) by { assert(ahead(w, n0, f0, g0, a1.ns@, f1)); reveal(ahead); }
            }
            f
        },
        Some((f2, s2)) => {
            let ghost a2 = *a;
            let j = i + 1;
            proof {
                assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies at_block(w, g0, *bd, *k) && #[trigger] stmts_go(w, *bd, k.statements@, j as nat, n0, f0, g0, a2.ns@, f2@, s2) by {
                    assert(stmts_go(w, *bd, k.statements@, i as nat, n0, f0, g0, a1.ns@, f1, s1));
                    assert(stmt_goes(w, *bd, k.statements@[i as int].kind, a1.ns@, f1, s1, a2.ns@, f2@, s2));
                    lemma_more(w, *bd, k.statements@, i as nat, n0, f0, g0, a1.ns@, f1, s1, a2.ns@, f2@, s2);
                }
            }
            proof { assert(forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> at_block(w, g0, *bd, *k)) by { assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies at_block(w, g0, *bd, *k) by { assert(stmts_go(w, *bd, k.statements@, i as nat, n0, f0, g0, a1.ns@, f1, s1)); } } }
            let r = from_x(rd, a, c, bd, k, j, f2, s2, Ghost(n0), Ghost(f0), Ghost(g0));
            proof { lemma_ext_trans(a1, a2, *a); }
            r
        },
    }
}

/// **The facts of the statements of the block that `st` is at**, or of the first of them.
pub fn ahead_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt) -> (r: Option<Vec<Fact>>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(f1) ==> facts_in(final(a).ns@, f1@) && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] ahead(w, old(a).ns@, fs@, *st, final(a).ns@, f1@),
{
    let ghost (a0, s0) = (*a, *st);
    proof { lemma_ext_refl(*a); }
    let s1 = st_copy(st);
    let ghost g1 = s1;
    proof { crate::ef_walk::lemma_like_in(a0.ns@, s0, s1); }
    let (bd, k) = here_x(c, &s1)?;
    let f = crate::tv_seg::facts_clone(fs);
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies at_block(w, g1, *bd, *k) && #[trigger] stmts_go(w, *bd, k.statements@, 0, a0.ns@, fs@, g1, a0.ns@, f@, s1) by { lemma_none(w, *bd, k.statements@, a0.ns@, fs@, g1); }
    }
    let r = from_x(rd, a, c, bd, k, 0, f, s1, Ghost(a0.ns@), Ghost(fs@), Ghost(g1));
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] ahead(w, a0.ns@, fs@, s0, a.ns@, r@) by {
            assert(ahead(w, a0.ns@, fs@, g1, a.ns@, r@));
            reveal(ahead);
            assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a0.ns@, s0, b, v, p) && facts_ok(a0.ns@, b.q, fs@) && knows(w, b) implies facts_ok(a.ns@, b.q, r@) || breaks(w, p) by { lemma_mir_like(a0.ns@, s0, g1, b, v, p); }
        }
    }
    Some(r)
}

/// `g` has a fact that `fs` has not.
pub fn has_new(fs: &Vec<Fact>, g: &Vec<Fact>) -> bool {
    let mut i: usize = 0;
    while i < g.len()
        decreases g.len() - i,
    {
        let mut k: usize = 0;
        while k < fs.len() && !(fs[k].t == g[i].t && fs[k].v == g[i].v)
            invariant i < g@.len(),
            decreases fs.len() - k,
        { k += 1; }
        if k == fs.len() { return true; }
        i += 1;
    }
    false
}

/// **A node with the facts of the block ahead.**
pub proof fn thm_led_ahead(z: Wk, f: nat, a0: Arena, a1: Arena, f0: Seq<Fact>, f1: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires
        tb_ok(z), ext(a0, a1), ms_in(a0.ns@, gl(z, f).stk, m), st_in(a0.ns@, st), forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] ahead(w, a0.ns@, f0, st, a1.ns@, f1),
        led(z, f, a1.ns@, f1, m, st, h),
    ensures led(z, f, a0.ns@, f0, m, st, h),
{
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, f0, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        lemma_hy(z, f, w, we);
        assert(seg(w, inv, hy, g, a1.ns@, f1, m, st, h)) by { reveal(led); assert(runs(z, w, we, n)); }
        assert(ahead(w, a0.ns@, f0, st, a1.ns@, f1));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(hy_of(z.t, we, f)(b));
            assert(facts_ok(a1.ns@, b.q, f1) || breaks(w, p)) by { reveal(ahead); }
            if breaks(w, p) {
                let (ch1, r) = choose|ch1: Ch, r: Er| ch_le(p.ch, ch1) && r is Ub && #[trigger] ends(w, ch1, p.c, St::Halt(EOut::Stop(r, p.c.io)));
                lemma_mir_stop(w, inv, p, ch1, r, h);
            } else {
                lemma_mac_ext(w, g, a0, a1, m, b, p);
                lemma_mir_ext(a0, a1, st, b, v, p);
            }
        }
    }
    reveal(led);
}

} // verus!
