//! CT-ASM GDOM cutover (docs/design/ct-asm.md §16.7): `ct_asm` from a certificate with a gdom part. The induction's
//! invariant is `desc ∧ grel_ok` (the entry's `GRel` holds); `rel_ok`, which the step lemmas and `gdom_sound::gctx`
//! take, follows from it by `rel_in` (the entry's NUM facts are `GRel` facts). Per step, `gdom_sound::st_gedge` gives
//! the named entry's facts (a dead edge cannot be taken) and `gedge_ok`'s window order its `desc` and `agree`.
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::gdom::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_cert::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{cert_ok, env, insn_at, seed_state};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::{holds, lin, nu, rel_ok, Fact, Var};
#[cfg(verus_keep_ghost)]
use crate::seed::{entry_ok, pub_eq, rsp, wrap, Seed};
#[cfg(verus_keep_ghost)]
use crate::sem::{run_root, step, Ctx, Leak, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::{ct_asm, ctx_of, parts_at_declass, same_obs};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::le_base;
use vstd::prelude::*;

verus! {

/// Every entry meets its gdom part, and its NUM facts are `GRel` facts.
pub open spec fn gall(e: Env, at: Seq<(u64, AbsState)>, g: Seq<GEnt>) -> bool {
    forall|k: int| 0 <= k < at.len() ==> #[trigger] gok_at(e, at, g, k) && rel_in(at[k].1@.rel, g[k].rel@)
}

/// `fact_lf` means what the fact does.
pub proof fn lemma_glin3(n: spec_fn(Var) -> int, g: Fact)
    ensures glin(n, fact_lf(g).ts) == lin(n, g),
{
    let ts = fact_lf(g).ts;
    assert(ts.drop_last() =~= seq![(g.t0.v, g.t0.a as int), (g.t1.v, g.t1.a as int)]);
    assert(ts.drop_last().drop_last() =~= seq![(g.t0.v, g.t0.a as int)]);
    assert(ts.drop_last().drop_last().drop_last() =~= Seq::<(Var, int)>::empty());
    reveal_with_fuel(glin, 4);
}

/// `rel_in` and `grel_ok` give `rel_ok`.
pub proof fn lemma_rel_in(e: Env, f: Frame, a: AbsSt, ga: GRelS, s: MState)
    requires rel_in(a.rel, ga), grel_ok(e, f, a, ga, s),
    ensures rel_ok(e, f, a, s),
{
    reveal(rel_ok);
    let n = nu(e, f, a, s);
    assert forall|j: int| 0 <= j < a.rel.facts.len() implies holds(n, #[trigger] a.rel.facts[j]) by {
        let g = a.rel.facts[j];
        assert(ga.fs.contains(fact_lf(g)));
        let q = choose|q: int| 0 <= q < ga.fs.len() && ga.fs[q] == fact_lf(g);
        assert(gholds(n, ga.fs[q]));
        lemma_glin3(n, g);
    }
}

/// One run from a state an entry describes, its facts holding, never faults.
pub proof fn lemma_run1g(e: Env, f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s: MState, n: nat)
    requires
        gall(e, at, g), g.len() == at.len(), steps_all(e), dec_sound(e), st_gedge(e),
        0 <= k < at.len(), s.rip == wrap(f.b + at[k].0), desc(e, f, at[k].1@, s), grel_ok(e, f, at[k].1@, g[k].rel@, s),
    ensures !(run_root(ctx_of(e.img, e.seed, f.b), s, f.ret, f.rsp0, n).outcome is Faulted),
    decreases n,
{
    let c = ctx_of(e.img, e.seed, f.b);
    if returned(f, s) || n == 0 {
    } else {
        let pc = at[k].0;
        let a = at[k].1@;
        assert(gok_at(e, at, g, k) && rel_in(a.rel, g[k].rel@));
        lemma_rel_in(e, f, a, g[k].rel@, s);
        let (i, len) = insn_at(e.img, pc)->Some_0;
        let succ = post(e, i, pc, len, a)->Some_0;
        assert(at_pc(e, f, pc, s));
        lemma_steps_grp(e, i);
        assert(one_ok(e, grp(i), f, pc, a, s));
        match step(c, s) {
            StepOut::Next(t, l) => {
                if returned(f, t) {
                    assert(run_root(c, t, f.ret, f.rsp0, (n - 1) as nat).outcome is Returned);
                } else {
                    let j = choose|j: int| #[trigger] at_succ(e, f, succ, j, t);
                    assert(gctx(e, f, pc, a, s, i, len, succ, t, j));
                    assert(gedge_ok(e, at, g, k, i, len, succ, j));
                    match g[k].wit@[j] {
                        EdgeWit::Dead { .. } => {},
                        EdgeWit::To { k: k2, ws, .. } => {
                            let k2 = k2 as int;
                            lemma_le_desc(e, f, crate::gdom_cert::wnar(succ[j].1, ws@), at[k2].1@, t);
                            lemma_run1g(e, f, at, g, k2, t, (n - 1) as nat);
                        },
                    }
                }
            },
            _ => {},
        }
    }
}

/// `lemma_run2g_to`'s entry: its instruction and `post` exist, and both runs stand at it with its relations.
#[verifier::spinoff_prover]
pub proof fn lemma_run2g_ctx(e: Env, f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s1: MState, s2: MState)
    -> (r: (crate::isa::Instr, nat, Seq<(u64, AbsSt)>))
    requires
        gall(e, at, g), g.len() == at.len(), steps_all(e), dec_sound(e), st_gedge(e),
        0 <= k < at.len(), s1.rip == wrap(f.b + at[k].0), rel(e, f, at[k].1@, s1, s2),
        grel_ok(e, f, at[k].1@, g[k].rel@, s1), grel_ok(e, f, at[k].1@, g[k].rel@, s2),
        !returned(f, s1),
    ensures
        insn_at(e.img, at[k].0) == Some((r.0, r.1)), post(e, r.0, at[k].0, r.1, at[k].1@) == Some(r.2),
        at_pc(e, f, at[k].0, s1), at_pc(e, f, at[k].0, s2),
        crate::rel::rel_ok(e, f, at[k].1@, s1), crate::rel::rel_ok(e, f, at[k].1@, s2),
{
    let pc = at[k].0;
    let a = at[k].1@;
    assert(gok_at(e, at, g, k) && rel_in(a.rel, g[k].rel@));
    lemma_rel_in(e, f, a, g[k].rel@, s1);
    lemma_rel_in(e, f, a, g[k].rel@, s2);
    let (i, len) = insn_at(e.img, pc)->Some_0;
    let succ = post(e, i, pc, len, a)->Some_0;
    assert(a.gpr[4].sec == 0);
    assert(lanes_eq(a.gpr[4].sec, s1.gpr[4], s2.gpr[4]));
    lemma_lanes_all(s1.gpr[4], s2.gpr[4]);
    assert(at_pc(e, f, pc, s1));
    assert(at_pc(e, f, pc, s2));
    (i, len, succ)
}

/// `lemma_run2g_to`'s successor: the edge both runs take, alike (`two_ok`).
#[verifier::spinoff_prover]
pub proof fn lemma_run2g_j(e: Env, f: Frame, pc: u64, a: AbsSt, i: crate::isa::Instr, len: nat, succ: Seq<(u64, AbsSt)>,
    s1: MState, s2: MState, t1: MState, l1: Seq<Leak>, t2: MState, l2: Seq<Leak>) -> (j: int)
    requires
        steps_all(e), insn_at(e.img, pc) == Some((i, len)), post(e, i, pc, len, a) == Some(succ),
        at_pc(e, f, pc, s1), at_pc(e, f, pc, s2), desc(e, f, a, s1), desc(e, f, a, s2),
        crate::rel::rel_ok(e, f, a, s1), crate::rel::rel_ok(e, f, a, s2), agree(e, f, a, s1, s2),
        step(ctx_of(e.img, e.seed, f.b), s1) == StepOut::Next(t1, l1), step(ctx_of(e.img, e.seed, f.b), s2) == StepOut::Next(t2, l2),
        !parts_at_declass(l1, l2), !(returned(f, t1) && returned(f, t2)),
    ensures
        gctx(e, f, pc, a, s1, i, len, succ, t1, j), gctx(e, f, pc, a, s2, i, len, succ, t2, j),
        agree(e, f, succ[j].1, t1, t2),
{
    lemma_steps_grp(e, i);
    assert(two_ok(e, grp(i), f, pc, a, s1, s2));
    let j = choose|j: int| #[trigger] at_succ(e, f, succ, j, t1) && at_succ(e, f, succ, j, t2)
        && agree(e, f, succ[j].1, t1, t2);
    assert(gctx(e, f, pc, a, s1, i, len, succ, t1, j));
    assert(gctx(e, f, pc, a, s2, i, len, succ, t2, j));
    j
}

/// `lemma_run2g`'s step to a successor entry: two runs that step on together (no declassify, not both returned) land
/// in a related pair at the entry the edge's witness names, its facts holding in both.
#[verifier::spinoff_prover]
pub proof fn lemma_run2g_to(e: Env, f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s1: MState, s2: MState,
    t1: MState, l1: Seq<Leak>, t2: MState, l2: Seq<Leak>) -> (k2: int)
    requires
        gall(e, at, g), g.len() == at.len(), steps_all(e), dec_sound(e), st_gedge(e),
        0 <= k < at.len(), s1.rip == wrap(f.b + at[k].0), rel(e, f, at[k].1@, s1, s2),
        grel_ok(e, f, at[k].1@, g[k].rel@, s1), grel_ok(e, f, at[k].1@, g[k].rel@, s2),
        !returned(f, s1),
        step(ctx_of(e.img, e.seed, f.b), s1) == StepOut::Next(t1, l1), step(ctx_of(e.img, e.seed, f.b), s2) == StepOut::Next(t2, l2),
        !parts_at_declass(l1, l2), !(returned(f, t1) && returned(f, t2)),
    ensures
        0 <= k2 < at.len(), t1.rip == wrap(f.b + at[k2].0), rel(e, f, at[k2].1@, t1, t2),
        grel_ok(e, f, at[k2].1@, g[k2].rel@, t1), grel_ok(e, f, at[k2].1@, g[k2].rel@, t2),
{
    let pc = at[k].0;
    let a = at[k].1@;
    let (i, len, succ) = lemma_run2g_ctx(e, f, at, g, k, s1, s2);
    let j = lemma_run2g_j(e, f, pc, a, i, len, succ, s1, s2, t1, l1, t2, l2);
    assert(gok_at(e, at, g, k));
    assert(gedge_ok(e, at, g, k, i, len, succ, j));
    match g[k].wit@[j] {
        EdgeWit::Dead { .. } => { assert(false); 0 },
        EdgeWit::To { k: k2, ws, .. } => {
            let k2 = k2 as int;
            let b1 = crate::gdom_cert::wnar(succ[j].1, ws@);
            lemma_le_desc(e, f, b1, at[k2].1@, t1);
            lemma_le_desc(e, f, b1, at[k2].1@, t2);
            crate::gdom_sound_cert::lemma_wnar_agree(e, f, succ[j].1, ws@, t1, t2);
            lemma_le_agree(e, f, b1, at[k2].1@, t1, t2);
            k2
        },
    }
}

/// The shape `two_ok` gives a step pair, without the successor: both halt alike, or both step on with one leak.
pub open spec fn two_shape(o1: StepOut, o2: StepOut) -> bool {
    match (o1, o2) {
        (StepOut::Halt(l1), StepOut::Halt(l2)) => l1 == l2,
        (StepOut::Next(_, l1), StepOut::Next(_, l2)) => parts_at_declass(l1, l2) || l1 == l2,
        _ => false,
    }
}

/// `lemma_run2g`'s view of the entry's instruction: `rsp` agrees (`post` demands it public), and an unreturned pair
/// steps in `two_shape`.
#[verifier::spinoff_prover]
pub proof fn lemma_run2g_two(e: Env, f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s1: MState, s2: MState)
    requires
        gall(e, at, g), g.len() == at.len(), steps_all(e), dec_sound(e), st_gedge(e),
        0 <= k < at.len(), s1.rip == wrap(f.b + at[k].0), rel(e, f, at[k].1@, s1, s2),
        grel_ok(e, f, at[k].1@, g[k].rel@, s1), grel_ok(e, f, at[k].1@, g[k].rel@, s2),
    ensures
        s1.gpr[4] == s2.gpr[4],
        !returned(f, s1) ==> two_shape(step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)),
{
    let pc = at[k].0;
    let a = at[k].1@;
    assert(gok_at(e, at, g, k) && rel_in(a.rel, g[k].rel@));
    lemma_rel_in(e, f, a, g[k].rel@, s1);
    lemma_rel_in(e, f, a, g[k].rel@, s2);
    let (i, len) = insn_at(e.img, pc)->Some_0;
    assert(a.gpr[4].sec == 0);
    assert(lanes_eq(a.gpr[4].sec, s1.gpr[4], s2.gpr[4]));
    lemma_lanes_all(s1.gpr[4], s2.gpr[4]);
    if !returned(f, s1) {
        assert(at_pc(e, f, pc, s1));
        assert(at_pc(e, f, pc, s2));
        lemma_steps_grp(e, i);
        assert(two_ok(e, grp(i), f, pc, a, s1, s2));
    }
}

/// The runs of `m` steps after a step pair observe alike, unless the pair parted at a declassify or both returned.
pub open spec fn next_obs(c: Ctx, f: Frame, o1: StepOut, o2: StepOut, m: nat) -> bool {
    match (o1, o2) {
        (StepOut::Next(t1, l1), StepOut::Next(t2, l2)) => parts_at_declass(l1, l2) || (returned(f, t1) && returned(f, t2))
            || same_obs(run_root(c, t1, f.ret, f.rsp0, m), run_root(c, t2, f.ret, f.rsp0, m)),
        _ => true,
    }
}

/// `lemma_run2g`'s run side: an unreturned pair whose steps are in `two_shape` and whose rests observe alike does too.
#[verifier::spinoff_prover]
proof fn lemma_run2g_obs(c: Ctx, f: Frame, s1: MState, s2: MState, n: nat)
    requires
        n > 0, !returned(f, s1), !returned(f, s2),
        two_shape(step(c, s1), step(c, s2)), next_obs(c, f, step(c, s1), step(c, s2), (n - 1) as nat),
    ensures same_obs(run_root(c, s1, f.ret, f.rsp0, n), run_root(c, s2, f.ret, f.rsp0, n)),
{
    hide(step);
    if let (StepOut::Next(t1, l1), StepOut::Next(t2, l2)) = (step(c, s1), step(c, s2)) {
        let r1 = run_root(c, t1, f.ret, f.rsp0, (n - 1) as nat);
        let r2 = run_root(c, t2, f.ret, f.rsp0, (n - 1) as nat);
        if parts_at_declass(l1, l2) {
            lemma_parts_ext(l1, l2, r1.trace, r2.trace);
        } else if returned(f, t1) && returned(f, t2) {
            assert(r1.trace == Seq::<Leak>::empty() && r2.trace == Seq::<Leak>::empty());
        } else {
            lemma_obs_prefix(l1, r1, r2);
        }
    }
}

/// Two runs from a related pair at an entry, its facts holding in both, never fault and observe alike.
#[verifier::spinoff_prover]
pub proof fn lemma_run2g(e: Env, f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s1: MState, s2: MState, n: nat)
    requires
        gall(e, at, g), g.len() == at.len(), steps_all(e), dec_sound(e), st_gedge(e),
        0 <= k < at.len(), s1.rip == wrap(f.b + at[k].0), rel(e, f, at[k].1@, s1, s2),
        grel_ok(e, f, at[k].1@, g[k].rel@, s1), grel_ok(e, f, at[k].1@, g[k].rel@, s2),
    ensures ({
        let r1 = run_root(ctx_of(e.img, e.seed, f.b), s1, f.ret, f.rsp0, n);
        let r2 = run_root(ctx_of(e.img, e.seed, f.b), s2, f.ret, f.rsp0, n);
        !(r1.outcome is Faulted) && !(r2.outcome is Faulted) && same_obs(r1, r2)
    }),
    decreases n,
{
    let c = ctx_of(e.img, e.seed, f.b);
    lemma_run2g_two(e, f, at, g, k, s1, s2);
    lemma_run1g(e, f, at, g, k, s1, n);
    lemma_run1g(e, f, at, g, k, s2, n);
    if !returned(f, s1) && n > 0 {
        if let (StepOut::Next(t1, l1), StepOut::Next(t2, l2)) = (step(c, s1), step(c, s2)) {
            if !parts_at_declass(l1, l2) && !(returned(f, t1) && returned(f, t2)) {
                let k2 = lemma_run2g_to(e, f, at, g, k, s1, s2, t1, l1, t2, l2);
                lemma_run2g(e, f, at, g, k2, t1, t2, (n - 1) as nat);
            }
        }
        lemma_run2g_obs(c, f, s1, s2, n);
    }
}

/// The composition's two lemmas (§16.5), from L1 to L9.
pub proof fn lemma_gsteps(e: Env)
    ensures st_gedge(e), st_gseed(e),
{
    crate::gdom_sound_cert::lemma_st_gdom();
    crate::gdom_sound_cert::lemma_gdom(e);
}

/// What `cert_ok` gives with a gdom part: `gall`, and the entry the seed's witness names, above the seed.
pub proof fn lemma_gpart(img: Image, sym: u64, seed: Seed, cert: Cert) -> (k: int)
    requires cert_ok(img, sym, seed, cert), cert.g@.len() > 0,
    ensures
        gall(env(img, seed, cert.depth as nat), cert.at@, cert.g@), cert.g@.len() == cert.at@.len(),
        0 <= k < cert.at@.len(), cert.at@[k].0 == sym, le_base(seed_state(seed), cert.at@[k].1@),
        gseed_ok(sym, seed, cert.at@, cert.g@, cert.g0),
        cert.g0 matches Some(EdgeWit::To { k: k2, .. }) && k2 == k,
{
    let (e, at, g) = (env(img, seed, cert.depth as nat), cert.at@, cert.g@);
    assert(crate::gdom_cert::gcert_ok(img, sym, seed, cert));
    assert forall|k: int| 0 <= k < at.len() implies #[trigger] gok_at(e, at, g, k) && rel_in(at[k].1@.rel, g[k].rel@) by {
        assert(gent(e, at, g, k));
    }
    match cert.g0 { Some(EdgeWit::To { k, .. }) => k as int, _ => 0 }
}

/// `sound::lemma_cert_ct_given` for a certificate with a gdom part.
pub proof fn lemma_cert_ct_g(img: Image, sym: u64, seed: Seed, cert: Cert)
    requires
        cert_ok(img, sym, seed, cert), cert.g@.len() > 0,
        steps_all(env(img, seed, cert.depth as nat)),
    ensures ct_asm(img, sym, seed, cert.depth as nat),
{
    hide(cert_ok);
    let d = cert.depth as nat;
    assert forall|b: u64, ret: u64, s1: MState, s2: MState, n: nat|
        #![trigger run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n)]
        entry_ok(img, b, sym, ret, seed, d, s1) && entry_ok(img, b, sym, ret, seed, d, s2) && pub_eq(img, b, seed, s1, s2) implies
            !(run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n).outcome is Faulted)
            && !(run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n).outcome is Faulted)
            && same_obs(run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n)) by {
        lemma_root_g(img, sym, seed, cert, b, ret, s1, s2, n);
    }
}

/// `lemma_cert_ct_g` for one pair of root runs.
#[verifier::spinoff_prover]
proof fn lemma_root_g(img: Image, sym: u64, seed: Seed, cert: Cert, b: u64, ret: u64, s1: MState, s2: MState, n: nat)
    requires
        cert_ok(img, sym, seed, cert), cert.g@.len() > 0,
        steps_all(env(img, seed, cert.depth as nat)),
        entry_ok(img, b, sym, ret, seed, cert.depth as nat, s1), entry_ok(img, b, sym, ret, seed, cert.depth as nat, s2),
        pub_eq(img, b, seed, s1, s2),
    ensures
        !(run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n).outcome is Faulted),
        !(run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n).outcome is Faulted),
        same_obs(run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n)),
{
    let d = cert.depth as nat;
    let e = env(img, seed, d);
    let f = frame_of(seed, b, ret, s1);
    let k = lemma_gpart(img, sym, seed, cert);
    lemma_gsteps(e);
    lemma_root_seed(img, sym, seed, d, cert.at@, cert.g@, cert.g0, k, b, ret, s1, s2);
    lemma_dec_sound(e);
    lemma_run2g(e, f, cert.at@, cert.g@, k, s1, s2, n);
}

/// The root entry `k` describes both runs' first states, with `grel_ok`.
#[verifier::spinoff_prover]
proof fn lemma_root_seed(img: Image, sym: u64, seed: Seed, d: nat, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, w: Option<EdgeWit>, k: int,
    b: u64, ret: u64, s1: MState, s2: MState)
    requires
        st_gseed(env(img, seed, d)), gseed_ok(sym, seed, at, g, w), w matches Some(EdgeWit::To { k: k2, .. }) && k2 == k,
        0 <= k < at.len(), g.len() == at.len(), at[k].0 == sym, le_base(seed_state(seed), at[k].1@),
        entry_ok(img, b, sym, ret, seed, d, s1), entry_ok(img, b, sym, ret, seed, d, s2), pub_eq(img, b, seed, s1, s2),
    ensures ({
        let (e, f) = (env(img, seed, d), frame_of(seed, b, ret, s1));
        &&& f.b == b && f.ret == ret && f.rsp0 == rsp(s1)
        &&& s1.rip == wrap(f.b + at[k].0) && rel(e, f, at[k].1@, s1, s2)
        &&& grel_ok(e, f, at[k].1@, g[k].rel@, s1) && grel_ok(e, f, at[k].1@, g[k].rel@, s2)
    }),
{
    let e = env(img, seed, d);
    let f = frame_of(seed, b, ret, s1);
    lemma_root_ent(img, sym, seed, d, at, g, w, k, b, ret, s1, s2);
    lemma_le_desc(e, f, seed_state(seed), at[k].1@, s1);
    lemma_le_desc(e, f, seed_state(seed), at[k].1@, s2);
    lemma_le_agree(e, f, seed_state(seed), at[k].1@, s1, s2);
}

/// The seed state relates both runs, and `g[k]` holds of both.
#[verifier::spinoff_prover]
proof fn lemma_root_ent(img: Image, sym: u64, seed: Seed, d: nat, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, w: Option<EdgeWit>, k: int,
    b: u64, ret: u64, s1: MState, s2: MState)
    requires
        st_gseed(env(img, seed, d)), gseed_ok(sym, seed, at, g, w), w matches Some(EdgeWit::To { k: k2, .. }) && k2 == k,
        entry_ok(img, b, sym, ret, seed, d, s1), entry_ok(img, b, sym, ret, seed, d, s2), pub_eq(img, b, seed, s1, s2),
    ensures ({
        let (e, f) = (env(img, seed, d), frame_of(seed, b, ret, s1));
        &&& f.b == b && f.ret == ret && f.rsp0 == rsp(s1)
        &&& rel(e, f, seed_state(seed), s1, s2)
        &&& 0 <= k < at.len() && grel_ok(e, f, at[k].1@, g[k].rel@, s1) && grel_ok(e, f, at[k].1@, g[k].rel@, s2)
    }),
{
    hide(desc);
    hide(entry_ok);
    hide(pub_eq);
    let e = env(img, seed, d);
    lemma_root_rel(img, b, sym, ret, seed, d, s1, s2);
    let f = frame_of(seed, b, ret, s1);
    lemma_root_grel(e, f, sym, seed, at, g, w, s1);
    lemma_root_grel(e, f, sym, seed, at, g, w, s2);
}

/// The seed state relates a root's two runs, which share one frame.
#[verifier::spinoff_prover]
proof fn lemma_root_rel(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s1: MState, s2: MState)
    requires entry_ok(img, b, sym, ret, seed, d, s1), entry_ok(img, b, sym, ret, seed, d, s2), pub_eq(img, b, seed, s1, s2),
    ensures ({
        let f = frame_of(seed, b, ret, s1);
        &&& f.b == b && f.ret == ret && f.rsp0 == rsp(s1) && f == frame_of(seed, b, ret, s2)
        &&& rel(env(img, seed, d), f, seed_state(seed), s1, s2)
        &&& desc(env(img, seed, d), f, seed_state(seed), s1) && desc(env(img, seed, d), f, seed_state(seed), s2)
    }),
{
    hide(desc);
    hide(entry_ok);
    hide(pub_eq);
    crate::sound_entry::lemma_entry_sound(img, seed, d);
    lemma_frame_of(seed, b, ret, s1);
    assert(crate::sound_entry::entries(img, b, sym, ret, seed, d, s1, s2)) by { reveal(crate::sound_entry::entries); }
    crate::sound_entry::lemma_frame_eq(img, b, sym, ret, seed, d, s1, s2);
}


/// `st_gseed` at the seed's witness.
#[verifier::spinoff_prover]
proof fn lemma_root_grel(e: Env, f: Frame, sym: u64, seed: Seed, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, w: Option<EdgeWit>, s: MState)
    requires
        st_gseed(e), gseed_ok(sym, seed, at, g, w), desc(e, f, seed_state(seed), s), e.seed == seed,
        entry_ok(e.img, f.b, sym, f.ret, seed, e.depth, s), f == frame_of(seed, f.b, f.ret, s),
    ensures w matches Some(EdgeWit::To { k, .. }) && (k as int) < at.len() && grel_ok(e, f, at[k as int].1@, g[k as int].rel@, s),
{
}

} // verus!
