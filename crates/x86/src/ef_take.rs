//! **A read from a place on terms** (docs/x86/bytes.md §2): `sem_eff_ev::get`, from a pair of the relation. It settles the number that the read may need (`ef_settle`), so it comes to
//! one result under every environment that agrees with the choices: undefined, or a value of the chunks given here.
#[cfg(verus_keep_ghost)]
use crate::ef_go::{agrees, nums_of, spot};
use crate::ef_load::read_seen;
use crate::ef_own::read_own;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_settle::{lemma_num_is, thm_settle_own, thm_settle_seen};
use crate::ef_sim::{Ch, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{ch_le, lemma_ch_refl};
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_store::lemma_st_facts;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{frozen, mem_rep};
use crate::tv_mem::Rg;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::lmem;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::pin;
use crate::tv_term::*;
use ctmir::mir::{MirCrate, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, target};
use ctmir::sem_eff::{EEnv, Er, Mem, Pl, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::get;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use ctmir::sem_eff_xt::x_szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use vstd::prelude::*;

verus! {

/// Reads at type `t` have a meaning: none stops as `Unsup`.
#[verifier::opaque]
pub open spec fn means(m: MirCrate, t: Ty) -> bool { forall|e: EEnv, mem: Mem, pl: Pl| pl.ty == t ==> !(#[trigger] get(m, e, mem, pl) matches Err(r) && r is Unsup) }

/// So has a typed copy.
#[verifier::opaque]
pub open spec fn copies(m: MirCrate, t: Ty) -> bool {
    forall|bs: Seq<ctmir::sem_eff::AB>| ctmir::sem_eff_ty::szal(m, t) matches Some((n, _)) && n == bs.len() ==> !(#[trigger] ctmir::sem_eff_ty::tnorm(m, t, bs) matches Err(r) && r is Unsup)
}

/// What the read at `pl` comes to from `p` under the choices `ch1`.
pub open spec fn get_at(w: Side, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, cs: Seq<Ck>, b: Bk, v: Vw, p: Pt, pl: Pl, ch1: Ch, o: Result<EV, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> get(w.m, e, p.c.mem, pl) == o
    &&& match o { Ok(x) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && x.ty == pl.ty && cks_ok(v, n1, b.q, cs, x.bs), Err(r) => r is Ub }
}

pub proof fn lemma_under_env(w: Side, ch: Ch)
    ensures under(w, spot(w.fx, ch, nums_of(ch)), ch), forall|e: EEnv| #[trigger] under(w, e, ch) ==> !e.strict && e.num is Some,
{
    lemma_ch_refl(ch);
    assert(agrees(nums_of(ch), ch));
}

/// A read asks the environment for nothing but the number at its place, and for that only if it reads a byte.
proof fn lemma_get_same(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, pl: Pl)
    requires
        !e.strict, !u.strict, e.num is Some, u.num is Some,
        (e.num->Some_0)(mem, pl.p) == (u.num->Some_0)(mem, pl.p)
            || (szal(m, pl.ty) matches Some((n, al)) ==> n == 0 || target(mem, pl.p, n) is None),
    ensures get(m, e, mem, pl) == get(m, u, mem, pl),
{
}

/// The result is one, if the number is settled or none is needed.
pub proof fn lemma_one(w: Side, ch1: Ch, mem: Mem, pl: Pl) -> (o: Result<EV, Er>)
    requires
        (szal(w.m, pl.ty) matches Some((n, al)) ==> n == 0 || target(mem, pl.p, n) is None) || forall|e: EEnv, u: EEnv| #![trigger under(w, e, ch1), under(w, u, ch1)]
            under(w, e, ch1) && under(w, u, ch1) ==> (e.num->Some_0)(mem, pl.p) == (u.num->Some_0)(mem, pl.p),
    ensures forall|e: EEnv| #[trigger] under(w, e, ch1) ==> get(w.m, e, mem, pl) == o, o == get(w.m, spot(w.fx, ch1, nums_of(ch1)), mem, pl),
{
    let u = spot(w.fx, ch1, nums_of(ch1));
    lemma_under_env(w, ch1);
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies get(w.m, e, mem, pl) == get(w.m, u, mem, pl) by { lemma_get_same(w.m, e, u, mem, pl); }
    get(w.m, u, mem, pl)
}

/// What `read_seen` and `read_own` say of the chunks `cs` for one pair: they are the value's, if the read at `pl` is defined and the numbers `e.num` are the machine's.
pub open spec fn reads(m: MirCrate, n0: Seq<Node>, n1: Seq<Node>, st: SSt, d: SPl, cs: Seq<Ck>, b: Bk, v: Vw, pl: Pl, e: EEnv) -> bool {
    let (n, al) = szal(m, d.ty)->Some_0;
    let s = virt(cx_of(b, v), n0, b.q, st.log@);
    get(m, e, v.mem, pl) is Ok && (n == 0 || (e.num matches Some(f) && match d.p {
        PK::Word(x) => crate::ef_load::shows(f, v.mem, pl.p, s, val(n0, b.q, x), n),
        PK::Own { ob, off } => crate::ef_own::shows_own(f, v.mem, pl.p, n0, b.q, st.obs@[ob as int].cs@, v.mem.objs[v.ob[ob as int] as int].bytes, val(n0, b.q, off) as nat),
    })) ==> cks_ok(v, n1, b.q, cs, get(m, e, v.mem, pl)->Ok_0.bs)
}

/// A read of bytes from a private object is from one that is known to be alive.
pub open spec fn alive_at(m: MirCrate, st: SSt, d: SPl) -> bool { d.p matches PK::Own { ob, .. } ==> (szal(m, d.ty) matches Some((n, _)) && n == 0) || (ob < st.obs@.len() && st.obs@[ob as int].live) }

/// The choices that settle what the read at `pl` needs.
proof fn lemma_settled(w: Side, ns: Seq<Node>, st: SSt, d: SPl, b: Bk, v: Vw, p: Pt, pl: Pl) -> (ch1: Ch)
    requires mir_ok(ns, st, b, v, p), pl_ok(v, ns, b.q, d, pl), szal(w.m, d.ty) is Some, alive_at(w.m, st, d),
    ensures ({
        let n = szal(w.m, d.ty)->Some_0.0;
        let s = virt(cx_of(b, v), ns, b.q, st.log@);
        &&& ch_le(p.ch, ch1) && mir_ok(ns, st, b, v, Pt { ch: ch1, ..p })
        &&& n > 0 && target(v.mem, pl.p, n) is Some ==> ch1.nu.contains_key((v.mem, pl.p)) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> (e.num matches Some(f) && match d.p {
            PK::Word(x) => crate::ef_load::shows(f, v.mem, pl.p, s, val(ns, b.q, x), n),
            PK::Own { ob, off } => crate::ef_own::shows_own(f, v.mem, pl.p, ns, b.q, st.obs@[ob as int].cs@, v.mem.objs[v.ob[ob as int] as int].bytes, val(ns, b.q, off) as nat),
        })
    }),
{
    hide(mir_ok);
    hide(under);
    let n = szal(w.m, d.ty)->Some_0.0;
    let y = cx_of(b, v);
    let s = virt(y, ns, b.q, st.log@);
    if n > 0 && target(v.mem, pl.p, n) is Some {
        assert(st_ok(y, ns, b.q, st, p.c)) by { reveal(mir_ok); }
        lemma_st_facts(y, ns, b.q, st, p.c);
        assert(obs_ok(v, ns, b.q, st.obs@));
        match d.p {
            PK::Word(x) => thm_settle_seen(w, ns, st, b, v, p, pl.p, val(ns, b.q, x), n, s),
            PK::Own { ob, off } => {
                assert forall|k: nat, a: nat| #[trigger] v.kn.copy.contains((k, a)) implies frozen(v.mem, k) by { reveal(mem_rep); }
                thm_settle_own(w, ns, st, b, v, p, pl.p, ob, off)
            },
        }
    } else {
        lemma_ch_refl(p.ch);
        assert(Pt { ch: p.ch, ..p } == p);
        p.ch
    }
}

/// **The read from one pair**, given what `read_seen` and `read_own` say of the chunks.
proof fn thm_take_at(w: Side, n0: Seq<Node>, a1: Arena, a0: Arena, f0: Seq<Fact>, st: SSt, d: SPl, cs: Seq<Ck>, b: Bk, v: Vw, p: Pt, pl: Pl)
    requires
        n0 == a0.ns@, ext(a0, a1), facts_in(n0, f0), st_in(n0, st), mir_ok(n0, st, b, v, p), facts_ok(n0, b.q, f0), pl_ok(v, n0, b.q, d, pl), szal(w.m, d.ty) is Some, means(w.m, d.ty), alive_at(w.m, st, d),
        forall|e: EEnv| #[trigger] reads(w.m, n0, a1.ns@, st, d, cs, b, v, pl, e),
    ensures exists|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, a1.ns@, f0, st, cs, b, v, p, pl, ch1, o),
{
    hide(mir_ok);
    hide(under);
    hide(cks_ok);
    let (n, al) = szal(w.m, d.ty)->Some_0;
    assert(v.mem == p.c.mem) by { reveal(mir_ok); lemma_st_facts(cx_of(b, v), n0, b.q, st, p.c); }
    let ch1 = lemma_settled(w, n0, st, d, b, v, p, pl);
    if n > 0 && target(v.mem, pl.p, n) is Some { lemma_num_is(w, ch1, v.mem, pl.p); }
    let u = spot(w.fx, ch1, nums_of(ch1));
    lemma_under_env(w, ch1);
    let o = lemma_one(w, ch1, v.mem, pl);
    match o {
        Ok(x) => {
            assert(reads(w.m, n0, a1.ns@, st, d, cs, b, v, pl, u));
            assert(load(false, v.mem, pl.p, n, al) is Ok);
            crate::ef_seg::lemma_mir_ext(a0, a1, st, b, v, Pt { ch: ch1, ..p });
            lemma_facts_ext(a0, a1, f0);
        },
        Err(r) => { reveal(means); assert(!(r is Unsup)); lemma_no_other(w.m, u, v.mem, pl, r); },
    }
    assert(get_at(w, a1.ns@, f0, st, cs, b, v, p, pl, ch1, o));
}

/// A read stops as undefined or as `Unsup`.
pub proof fn lemma_no_other(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, r: Er)
    requires get(m, e, mem, pl) == Err::<EV, Er>(r), !(r is Unsup),
    ensures r is Ub,
{
    ctmir::sem_eff_noenv::lemma_get(m, e, mem, pl);
    if let Some((n, al)) = szal(m, pl.ty) {
        if let Ok(bs) = load(e.strict, mem, pl.p, n, al) {
            ctmir::sem_eff_agree_n::lemma_norm_len(m, pl.ty, bs, ctmir::sem::tfuel(m));
            if let (Ok(x), Some(f)) = (ctmir::sem_eff_ty::tnorm(m, pl.ty, bs), e.num) {
                ctmir::sem_eff_agree_n::lemma_norm_len(m, pl.ty, ctmir::sem_eff_ev::as_nums(bs, x, f(mem, pl.p)), ctmir::sem::tfuel(m));
            }
        }
    }
}

/// **The claim of a read from the place `d`.**
#[verifier::opaque]
pub open spec fn get_goes(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, d: SPl, n1: Seq<Node>, cs: Seq<Ck>) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && #[trigger] pl_ok(v, n0, b.q, d, pl)
        ==> exists|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, n1, f0, st, cs, b, v, p, pl, ch1, o)
}

/// **A read from the place `d`.** Refused: what `read_seen` and `read_own` refuse, but for types of no bytes.
pub fn take(a: &mut Arena, c: &ctmir::sem_eff_xt::Cx, fs: &Vec<Fact>, st: &SSt, d: &SPl, fuel: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, *d), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(cs) ==> cks_in(final(a).ns@, cs@) && forall|w: Side| w.m == *c.m && means(*c.m, d.ty) ==> #[trigger] get_goes(w, old(a).ns@, fs@, *st, *d, final(a).ns@, cs@),
{
    let (n, _) = x_szal(c, d.ty)?;
    let ghost a0 = *a;
    let c0 = if n == 0 { Vec::new() } else {
        match d.p {
            PK::Word(x) => read_seen(a, c, fs, &st.log, x, d.ty, fuel)?,
            PK::Own { ob, off } => {
                if ob >= st.obs.len() || !st.obs[ob].live { return None; }
                read_own(a, c, &st.obs, ob, off, d.ty)?
            },
        }
    };
    let cs = crate::ef_nums::nums(c, d.ty, &c0);
    proof {
        assert(cks_in(a.ns@, c0@));
        assert forall|w: Side| w.m == *c.m && means(*c.m, d.ty) implies #[trigger] get_goes(w, a0.ns@, fs@, *st, *d, a.ns@, cs@) by {
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(a0.ns@, *st, b, v, p) && facts_ok(a0.ns@, b.q, fs@) && knows(w, b) && #[trigger] pl_ok(v, a0.ns@, b.q, *d, pl)
                implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, a.ns@, fs@, *st, cs@, b, v, p, pl, ch1, o) by {
                let s = virt(cx_of(b, v), a0.ns@, b.q, st.log@);
                assert(st_ok(cx_of(b, v), a0.ns@, b.q, *st, p.c));
                lemma_st_facts(cx_of(b, v), a0.ns@, b.q, *st, p.c);
                reveal(pinned);
                assert forall|e: EEnv| #[trigger] reads(w.m, a0.ns@, a.ns@, *st, *d, cs@, b, v, pl, e) by {
                    if n == 0 && get(w.m, e, v.mem, pl) is Ok { lemma_nothing(w.m, e, v.mem, pl); }
                    assert(pin(b.q, b.lay, b.s0) && mem_rep(v.kn, v.mem, v.l, s));
                    assert(reads(w.m, a0.ns@, a.ns@, *st, *d, c0@, b, v, pl, e));
                    ctmir::sem_eff_whole8::thm_came(w.m, e, v.mem, pl);
                }
                thm_take_at(w, a0.ns@, *a, a0, fs@, *st, *d, cs@, b, v, p, pl);
            }
            reveal(get_goes);
        }
    }
    Some(cs)
}

/// A value of no bytes.
proof fn lemma_nothing(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    requires get(m, e, mem, pl) is Ok, szal(m, pl.ty) matches Some((n, _)) && n == 0,
    ensures get(m, e, mem, pl)->Ok_0.bs.len() == 0,
{
    let (n, al) = szal(m, pl.ty)->Some_0;
    let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
    ctmir::sem_eff_agree_n::lemma_norm_len(m, pl.ty, bs, ctmir::sem::tfuel(m));
    if let Some(f) = e.num {
        let u = ctmir::sem_eff_ev::as_nums(bs, ctmir::sem_eff_ty::tnorm(m, pl.ty, bs)->Ok_0, f(mem, pl.p));
        ctmir::sem_eff_agree_n::lemma_norm_len(m, pl.ty, u, ctmir::sem::tfuel(m));
    }
}

} // verus!
