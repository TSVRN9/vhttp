//! **A copy of variable length in the table and in the walk** (docs/x86/calls.md §3).
#[cfg(verus_keep_ghost)]
use crate::ef_arrive::entry_ids;
#[cfg(verus_keep_ghost)]
use crate::ef_block::Reads;
use crate::ef_block::{here_x, stmts_n_x};
#[cfg(verus_keep_ghost)]
use crate::ef_bulk_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::svs_in;
use crate::ef_callee::SV;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
use crate::ef_end::st_copy;
use crate::ef_go::Went;
#[cfg(verus_keep_ghost)]
use crate::ef_haul::*;
#[cfg(not(verus_keep_ghost))]
use crate::ef_haul::Haul;
use crate::ef_haul_x::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::{ends_at, holds_at};
use crate::ef_leafs::scalars_x;
use crate::ef_led::*;
use crate::ef_match::{at_cut, called_from};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::opers_goes;
use crate::ef_state::SSt;
#[cfg(verus_keep_ghost)]
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
use crate::ef_walk::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::mem_img::{cpy_code_x, holds_x};
#[cfg(verus_keep_ghost)]
use crate::{mem_code::cpy_code, mem_img::holds};
use crate::tv_mx::ms_clone;
use crate::tv_seg::{arena_clone, facts_clone};
use crate::tv_sym::*;
use crate::tv_term::*;
use ctmir::mir::{Body, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, tidy};
use ctmir::sem_eff_idem::x_tidy;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_pointee, x_szal};
use vstd::prelude::*;

verus! {

/// What the checks of the table show of a copy.
pub open spec fn hc_ok(z: Wk, l: Hc) -> bool {
    z.up && stop_ok(z.t, l.c0) && stop_ok(z.t, l.c1) && l.c1.f == l.c0.f && l.to < z.t.cuts@.len() && holds(*z.img, l.c0.m.pc, cpy_code())
}

/// What the walk shows of the block before its copy.
pub open spec fn before(w: Side, h: Haul, a0: Arena, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, st1: SSt, a2: Arena, f2: Seq<Fact>, vs: Seq<SV>) -> bool {
    &&& at_block(w, st, h.bd, h.k) && copies(w.m, h) && neat(w.m, h, vs)
    &&& stmts_go(w, h.bd, h.k.statements@, h.n, a0.ns@, f0, st, a1.ns@, f1, st1) && opers_goes(w, h.bd, three(h.cp), 3, a1.ns@, f1, st1, a2.ns@, f2, vs)
}

/// **The node is a copy of variable length.**
pub proof fn thm_led_haul(z: Wk, i: int, h: Haul, a0: Arena, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, st1: SSt, a2: Arena, f2: Seq<Fact>, m: MS, vs: Seq<SV>, x: Trip)
    requires
        m.pc != OUT, tb_ok(z), 0 <= i < z.t.hauls@.len(), hc_ok(z, z.t.hauls@[i]), ext(a0, a2), ms_in(a0.ns@, gl(z, z.t.hauls@[i].c0.f as nat).stk, m),
        forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] before(w, h, a0, f0, st, a1, f1, st1, a2, f2, vs),
        forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] hauled(w, tab(z.t), h, a2.ns@, f2, m, st1, vs, x),
        x.c0 == z.t.hauls@[i].c0, x.c2 == z.t.cuts@[z.t.hauls@[i].to as int], x.f is Memcpy,
    ensures led(z, z.t.hauls@[i].c0.f as nat, a0.ns@, f0, m, st, Went { mir: true, mach: true }),
{
    let (l, t, g) = (z.t.hauls@[i], tab(z.t), Went { mir: true, mach: true });
    let f = l.c0.f as nat;
    assert(crate::ef_few::sites_few(t)) by { reveal(tb_ok); }
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, f0, m, st, g) by {
        let inv = inv_of(z.t, we, w);
        assert(before(w, h, a0, f0, st, a1, f1, st1, a2, f2, vs));
        assert(hauled(w, t, h, a2.ns@, f2, m, st1, vs, x));
        assert(holds_at(t, we, w, x.c2, inv)) by {
            reveal(holds_at);
            assert forall|p: Pt| #[trigger] ends_at(t, we, w, x.c2, p) implies inv(p) by {
                let (b, v) = choose|b: Bk, v: Vw| #[trigger] at(t, we, w, x.c2, b, v, p);
                assert(stands_at(z.t, we, w, l.to as int, b, v, p));
            }
        }
        thm_seg_haul(t, we, w, inv, h, a0, f0, st, a1, f1, st1, a2, f2, m, vs, x);
        lemma_seg_hy(z, f, w, we, a0.ns@, f0, m, st, g);
    }
    reveal(led);
}

/// The block before its copy: what then holds, the state, and the operands. `to`: the copy is a call, and leads there.
pub struct Fore<'a> { pub to: Option<usize>, pub fs: Vec<Fact>, pub st: SSt, pub vs: Vec<SV>, pub n: usize, pub bd: &'a Body, pub k: &'a TerminatorKind, pub h: Ghost<Haul>, pub a1: Ghost<Arena>, pub f1: Ghost<Seq<Fact>> }

/// What is left of the terminator.
pub open spec fn rest_is(h: Haul, to: Option<usize>, k: TerminatorKind) -> bool { (to is None <==> h.call is None) && h.rest == match to { Some(t) => TerminatorKind::Goto { target: t }, None => k } }

/// `y` says of the node what it should.
pub open spec fn fore_ok(z: Wk, a0: Arena, f0: Seq<Fact>, st: SSt, a2: Arena, y: Fore) -> bool {
    &&& facts_in(a2.ns@, y.fs@) && st_in(a2.ns@, y.st) && svs_in(a2.ns@, y.vs@) && y.vs@.len() == 3 && y.h@.bd == *y.bd && rest_is(y.h@, y.to, *y.k) && has_dest(y.h@, y.st) && y.h@.z == y.n && pointed(*z.c.m, y.h@, y.vs@[0].ty)
    &&& forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] before(w, y.h@, a0, f0, st, y.a1@, y.f1@, y.st, a2, y.fs@, y.vs@)
}

proof fn lemma_before(w: Side, h: Haul, a0: Arena, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, st1: SSt, a2: Arena, f2: Seq<Fact>, vs: Seq<SV>)
    requires
        at_block(w, st, h.bd, h.k), copies(w.m, h), crate::ef_leafs::scalars(w.m, vs), tidy(w.m, h.cp.src), tidy(w.m, h.cp.dst), tidy(w.m, h.cp.count),
        stmts_go(w, h.bd, h.k.statements@, h.n, a0.ns@, f0, st, a1.ns@, f1, st1), opers_goes(w, h.bd, three(h.cp), 3, a1.ns@, f1, st1, a2.ns@, f2, vs),
    ensures before(w, h, a0, f0, st, a1, f1, st1, a2, f2, vs),
{
    hide(tidy);
    let ds = three(h.cp);
    assert(ds[0] == h.cp.src && ds[1] == h.cp.dst && ds[2] == h.cp.count);
}

pub fn fore_x<'a>(z: &Wk<'a, '_>, a: &mut Arena, facts: &Vec<Fact>, st: SSt) -> (r: Option<Fore<'a>>)
    requires cx_ok(z.c), fit(*z.c.m), z.rd.ok(z.c), old(a).wf(), facts_in(old(a).ns@, facts@), st_in(old(a).ns@, st),
    ensures grown(*old(a), *final(a)), r matches Some(y) ==> fore_ok(*z, *old(a), facts@, st, *final(a), y),
{
    let ghost (a0, gs) = (*a, st);
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    let (bd, k) = here_x(&z.c, &st)?;
    let cp = ends_in(&z.c, bd, k)?;
    let (f1, s1) = stmts_n_x(z.rd, a, &z.c, bd, facts, st, &k.statements, cp.n)?;
    let ghost a1 = *a;
    let q = three_x(z.rd, a, &z.c, bd, &f1, &s1, cp.src, cp.dst, cp.count, Ghost(cp.cp@));
    proof { lemma_ext_trans(a0, a1, *a); crate::ef_block::lemma_st_in(a1, *a, s1); }
    let (f2, vs) = q?;
    let t = x_pointee(&z.c, vs[0].ty)?;
    let (n, al) = x_szal(&z.c, t)?;
    if !scalars_x(&z.c, &vs) || !x_tidy(&z.c, cp.src) || !x_tidy(&z.c, cp.dst) || !x_tidy(&z.c, cp.count) { return None; }
    let to = match cp.by {
        Some((to, u, l)) => { if u != t || n % 8 != 0 || al % 8 != 0 || s1.frs.len() == 0 || l >= s1.frs[s1.frs.len() - 1].locs.len() { return None; } Some(to) },
        None => None,
    };
    let ghost h = Haul { bd: *bd, k: *k, cp: cp.cp@, t, z: n as nat, al: al as nat, n: cp.n as nat, rest: match to { Some(t) => TerminatorKind::Goto { target: t }, None => k.terminator.kind }, call: cp.call@ };
    proof {
        assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] before(w, h, a0, facts@, gs, a1, f1@, s1, *a, f2@, vs@) by {
            lemma_before(w, h, a0, facts@, gs, a1, f1@, s1, *a, f2@, vs@);
        }
    }
    Some(Fore { to, fs: f2, st: s1, vs, n, bd, k: &k.terminator.kind, h: Ghost(h), a1: Ghost(a1), f1: Ghost(f1@) })
}

/// The table's `i`th copy is this one.
fn try_x(z: &Wk, f: usize, bs: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &Arena, facts: &Vec<Fact>, m: &MS, Ghost(gs): Ghost<SSt>, e: &Fore, i: usize) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, a0, facts@, *m, gs), grown(a0, *a), fore_ok(*z, a0, facts@, gs, *a, *e), i < z.t.hauls@.len(), z.t.hauls@[i as int].c0.f == f,
    ensures r ==> led(*z, f as nat, a0.ns@, facts@, *m, gs, Went { mir: true, mach: true }),
{
    let y = &z.t.hauls[i];
    let mut b = arena_clone(a);
    let ghost a2 = b;
    let (ids, ps) = at_cut(&y.c0, &mut b, &e.fs, m, &e.st);
    proof {
        reveal(z_ok);
        assert(hc_ok(*z, z.t.hauls@[i as int]));
        assert(stop_ok(z.t, y.c0) && stop_ok(z.t, y.c1));
        lemma_ext_trans(a0, a2, b);
        lemma_node_ext(*z, f, bs@, a0, b, facts@, *m, gs);
        crate::tv_cut::lemma_facts_ext(a2, b, e.fs@);
        crate::ef_block::lemma_st_in(a2, b, e.st);
        crate::ef_callee::lemma_svs_ext(a2, b, e.vs@);
    }
    let go = TerminatorKind::Goto { target: match e.to { Some(t) => t, None => 0 } };
    let k = if e.to.is_some() { &go } else { e.k };
    let x = haul_x(Ghost(tab(z.t)), &z.t.funs[f], z.rd, &z.c, &b, &e.fs, m, &e.st, bs, &e.vs, e.n, Ghost(e.h@), e.bd, k, y, &ids, &ps, &z.t.cuts[y.to]);
    match x {
        Some(x) => {
            proof {
                let h = e.h@;
                assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] before(w, h, a0, facts@, gs, e.a1@, e.f1@, e.st, b, e.fs@, e.vs@) by {
                    assert(before(w, h, a0, facts@, gs, e.a1@, e.f1@, e.st, *a, e.fs@, e.vs@));
                    lemma_opers_ext(w, h.bd, h, e.a1@, e.f1@, e.st, *a, e.fs@, e.vs@, b);
                }
                thm_led_haul(*z, i as int, h, a0, facts@, gs, e.a1@, e.f1@, e.st, b, e.fs@, *m, e.vs@, x@);
            }
            true
        },
        None => false,
    }
}

/// **The machine is at `memcpy` and its length is nothing that is known; MIR's block ends in the copy.**
pub fn haul_on(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, lg: &mut Lg) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, Went { mir: true, mach: true }),
{
    let ghost a0 = *a;
    proof { crate::tv_mt::lemma_ext_refl(*a); reveal(z_ok); }
    let code = cpy_code_x();
    if !holds_x(z.img, m.pc, &code) { return false; }
    let st0 = st_copy(st);
    let ghost gs = st0;
    proof { lemma_like_in(a0.ns@, *st, st0); }
    let e = match fore_x(z, a, facts, st0) { Some(e) => e, None => return false };
    let (_, pc) = match called_from(a, m) { Some(x) => x, None => return false };
    let mut i: usize = 0;
    while i < z.t.hauls.len()
        invariant m.pc != OUT, z_ok(*z), grown(a0, *a), node(*z, f, bs@, a0, facts@, *m, gs), crate::ef_end::st_like(*st, gs), fore_ok(*z, a0, facts@, gs, *a, e), a0 == *old(a),
        decreases z.t.hauls.len() - i,
    {
        let y = &z.t.hauls[i];
        if y.c0.f == f && y.c1.m.pc == pc && y.c0.m.pc == m.pc && try_x(z, f, bs, Ghost(a0), a, facts, m, Ghost(gs), &e, i) {
            proof { lemma_led_like(*z, f as nat, a0.ns@, facts@, *m, *st, *m, gs, Went { mir: true, mach: true }); }
            return true;
        }
        i += 1;
    }
    if lg.ask { lg.hits.push(Hit { f, to: 0, leaf: None, haul: true, a: Arena { ns: a.ns.clone() }, facts: e.fs, m: ms_clone(m, m.pc), st: e.st }); }
    false
}

/// The operands in a larger arena.
proof fn lemma_opers_ext(w: Side, bd: Body, h: Haul, a1: Arena, f1: Seq<Fact>, st: SSt, a2: Arena, f2: Seq<Fact>, vs: Seq<SV>, b: Arena)
    requires opers_goes(w, bd, three(h.cp), 3, a1.ns@, f1, st, a2.ns@, f2, vs), ext(a2, b), facts_in(a2.ns@, f2), st_in(a2.ns@, st), svs_in(a2.ns@, vs),
    ensures opers_goes(w, bd, three(h.cp), 3, a1.ns@, f1, st, b.ns@, f2, vs),
{
    reveal(opers_goes);
    crate::tv_cut::lemma_facts_ext(a2, b, f2);
    let ds = three(h.cp);
    assert forall|b0: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a1.ns@, st, b0, v, p) && facts_ok(a1.ns@, b0.q, f1) && knows(w, b0) implies
        exists|ch1: Ch, o: Result<Seq<ctmir::sem_eff::EV>, ctmir::sem_eff::Er>| #[trigger] crate::ef_site::opers_at(w, bd, ds, 3, b.ns@, f2, st, vs, b0, v, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<Seq<ctmir::sem_eff::EV>, ctmir::sem_eff::Er>| #[trigger] crate::ef_site::opers_at(w, bd, ds, 3, a2.ns@, f2, st, vs, b0, v, p, ch1, o);
        if let Ok(xs) = o {
            lemma_mir_ext(a2, b, st, b0, v, Pt { ch: ch1, ..p });
            crate::ef_callee::lemma_svs_ext(a2, b, vs);
        }
        assert(crate::ef_site::opers_at(w, bd, ds, 3, b.ns@, f2, st, vs, b0, v, p, ch1, o));
    }
}

} // verus!
