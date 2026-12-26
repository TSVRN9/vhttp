//! **What a function has written to its frame ahead of MIR, over a call** (docs/x86/calls.md 2.4a). The compiler puts a value into the bytes of a local that MIR has not begun, and a call comes in between. The bytes
//! are in a hole, so of memory a waiting activation knows nothing there; but no object that others may see is there either, none can be made there, and so no piece above may write them. `Site::bare` has them: the
//! caller finds them as it left them.
use crate::ef_act::*;
use crate::ef_call::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
use crate::ef_join::*;
#[cfg(verus_keep_ghost)]
use crate::ef_logs::{lit, reads};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_sight::Sp;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::valn;
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::is_block;
use vstd::prelude::*;

verus! {

// ---- the check ----

/// `bare_sizes`.
pub fn bare_sizes_x(u: &Fun, u2: &Fun, s: &Site, x: &Ent) -> (r: bool)
    ensures r ==> bare_sizes(*u, *u2, *s, *x),
{
    let mut j: usize = 0;
    while j < s.bare.len()
        invariant j <= s.bare@.len(), forall|i: int| 0 <= i < j ==> bare_size(*u, *u2, *x, #[trigger] s.bare@[i]),
        decreases s.bare@.len() - j,
    {
        let k = &s.bare[j];
        let n = k.n as u64;
        if !(k.n == 1 || k.n == 2 || k.n == 4 || k.n == 8) || n > k.off || x.d < 8 || k.off > x.d - 8 { return false; }
        if !crate::ef_see::holed(u, &Sp { o: 0, n: k.n as usize, pos: k.off, x: 0, fs: Ghost(Seq::empty()) }) { return false; }
        if let (Some(m), Place::Frame(o)) = (u2.area, &x.ar) { if !((m <= *o && *o - m >= k.off) || k.off - n >= *o) { return false; } }
        j += 1;
    }
    true
}

/// `bares_off`.
pub fn bares_off_x(s: &Site, u: &Fun, a: &Arena, fs: &Vec<Fact>, st: &SSt) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures r ==> bares_off(a.ns@, fs@, *s, *u, *st),
{
    let mut j: usize = 0;
    while j < s.bare.len()
        invariant j <= s.bare@.len(), a.wf(), facts_in(a.ns@, fs@), forall|i: int| 0 <= i < j ==> crate::ef_sight::pubs_off(a.ns@, spot((#[trigger] s.bare@[i]).off, s.bare@[i].n as u64, fs@), u.g.stk, *st),
        decreases s.bare@.len() - j,
    {
        let k = &s.bare[j];
        if k.n as u64 > k.off { return false; }
        if !crate::ef_see::alone(a, fs, &Sp { o: 0, n: k.n as usize, pos: k.off, x: 0, fs: Ghost(fs@) }, u.g.stk, st) { return false; }
        j += 1;
    }
    true
}

/// Where the facts hold, the machine's writes leave the site's term there.
#[verifier::opaque]
pub open spec fn bare_is(sa: Seq<Node>, k: Slot, s1: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS) -> bool {
    forall|q: Rho| lit(q, None) && #[trigger] facts_ok(ns, q, fs) ==> bare_same(sa, sq(ns, q, s1), k, ns, q, m.log@)
}

pub open spec fn bares_is(s: Site, s1: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS) -> bool { forall|j: int| 0 <= j < s.bare@.len() ==> bare_is(s.a.ns@, #[trigger] s.bare@[j], s1, ns, fs, m) }

pub open spec fn is_rsp(ns: Seq<Node>, i: usize) -> bool { i < ns.len() && ns[i as int] == Node::Var(V_RSP) }

fn bare_one(cs: &Arena, k: &Slot, s1: &Vec<usize>, rsp: usize, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, m: &MS) -> (r: bool)
    requires jn_ok(*cs, s1@, a0, *old(a), fs@), n_ok(k.n), is_rsp(a0.ns@, rsp), log_in(a0.ns@, m.log@),
    ensures jn_ok(*cs, s1@, a0, *final(a), fs@), r ==> bare_is(cs.ns@, *k, s1@, a0.ns@, fs@, *m),
{
    if k.off == 0 { return false; }
    let ghost a1 = *a;
    let p = crate::tv_words::offset(a, rsp, u64::MAX - k.off + 1);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); crate::tv_cut::lemma_facts_ext(a0, a2, fs@); lemma_lmem_ext(a0, a2, rho0(), m.log@); }
    let x = crate::ef_logs::read(a, fs, &m.log, p, k.n);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); crate::tv_cut::lemma_facts_ext(a0, a3, fs@); lemma_ids_ext(a0, a3, s1@); }
    let x = match x { Some(x) => x, None => return false };
    let r = term_same(cs, k.t, s1, Ghost(a3), a, fs, x);
    proof {
        lemma_ext_trans(a0, a3, *a);
        if r {
            assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a2.ns@, q, p) == wrap(q.vars[V_RSP as int] - k.off) by {
                lemma_ext_val(a0, a1, q, rsp);
                assert(val(a0.ns@, q, rsp) == q.vars[V_RSP as int]);
            }
            lemma_bare_is(cs.ns@, *k, s1@, a0, a2, a3, fs@, *m, p, x);
        }
    }
    r
}

proof fn lemma_bare_is(sa: Seq<Node>, k: Slot, s1: Seq<usize>, a0: Arena, a2: Arena, a3: Arena, fs: Seq<Fact>, m: MS, p: usize, x: usize)
    requires
        ext(a0, a2), ext(a0, a3), facts_in(a0.ns@, fs), log_in(a0.ns@, m.log@), ids_in(a0.ns@, s1), forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a2.ns@, q, p) == wrap(q.vars[V_RSP as int] - k.off),
        reads(a2.ns@, fs, m.log@, p, k.n, a3.ns@, x), term_is(sa, k.t, s1, a3.ns@, fs, x),
    ensures bare_is(sa, k, s1, a0.ns@, fs, m),
{
    crate::tv_cut::lemma_facts_ext(a0, a2, fs);
    crate::tv_cut::lemma_facts_ext(a0, a3, fs);
    lemma_ids_ext(a0, a3, s1);
    reveal(bare_is);
    assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs) implies bare_same(sa, sq(a0.ns@, q, s1), k, a0.ns@, q, m.log@) by {
        let (lay, s0) = choose|lay: crate::abi::Layout, s0: crate::state::MState| #[trigger] pin(q, lay, s0);
        lemma_lmem_ext(a0, a2, q, m.log@);
        assert(facts_ok(a2.ns@, q, fs) && facts_ok(a3.ns@, q, fs));
        assert(valn(a3.ns@, q, s1) == valn(a0.ns@, q, s1));
        assert(val(a2.ns@, q, p) == wrap(q.vars[V_RSP as int] - k.off));
        assert(pin(q, lay, s0));
        reveal(reads);
    }
}

pub fn bares_x(s: &Site, s1: &Vec<usize>, rsp: usize, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, m: &MS) -> (r: bool)
    requires jn_ok(s.a, s1@, a0, *old(a), fs@), is_rsp(a0.ns@, rsp), log_in(a0.ns@, m.log@), forall|i: int| 0 <= i < s.bare@.len() ==> n_ok((#[trigger] s.bare@[i]).n),
    ensures jn_ok(s.a, s1@, a0, *final(a), fs@), r ==> bares_is(*s, s1@, a0.ns@, fs@, *m),
{
    let mut j: usize = 0;
    while j < s.bare.len()
        invariant
            j <= s.bare@.len(), jn_ok(s.a, s1@, a0, *a, fs@), is_rsp(a0.ns@, rsp), log_in(a0.ns@, m.log@), forall|i: int| 0 <= i < s.bare@.len() ==> n_ok((#[trigger] s.bare@[i]).n),
            forall|i: int| 0 <= i < j ==> bare_is(s.a.ns@, #[trigger] s.bare@[i], s1@, a0.ns@, fs@, *m),
        decreases s.bare@.len() - j,
    {
        if !bare_one(&s.a, &s.bare[j], s1, rsp, Ghost(a0), a, fs, m) { return false; }
        j += 1;
    }
    true
}

pub proof fn lemma_bares_are(s: Site, u: Fun, s1: Seq<usize>, ids: Seq<usize>, ns: Seq<Node>, q: Rho, fs: Seq<Fact>, m: MS, st: SSt)
    requires bares_is(s, s1, ns, fs, m), bares_off(ns, fs, s, u, st), facts_ok(ns, q, fs), lit(q, None), sq(ns, q, s1) == vars_at(ns, q, ids),
    ensures bares_are(s.a.ns@, vars_at(ns, q, ids), s, u, ns, q, m, st),
{
    reveal(bares_are);
    assert forall|i: int| 0 <= i < s.bare@.len() implies bare_same(s.a.ns@, vars_at(ns, q, ids), #[trigger] s.bare@[i], ns, q, m.log@) by { assert(bare_is(s.a.ns@, s.bare@[i], s1, ns, fs, m)); reveal(bare_is); }
}

// ---- the caller waits so ----

/// What the check says of the numbers.
proof fn lemma_bare_nums(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({
        let (s, u) = (t.sites[x.t as int], t.funs[t.sites[x.t as int].f as int]);
        &&& c.f == s.to && bare_sizes(u, t.funs[c.f as int], s, x) && bares_are(s.a.ns@, vars_at(ns, b.q, x.ids@), s, u, ns, b.q, m, st) && b.q.vars[V_RSP as int] == b.lay.rsp && b.lay.rsp + 8 <= u64::MAX && x.d <= b.lay.rsp
        &&& forall|z: u64| in_hole(u.hs@, b.lay, z) ==> #[trigger] b.q.may.contains((z, false))
    }),
{
    hide(mir_ok);
}

proof fn lemma_apart_one(t: Tab, x: Ent, b: Bk, a: Act, u: Fun, u2: Fun, k: Slot)
    requires a.lay == b.lay, sp_of(t, a) == b.lay.rsp - x.d + 8, bare_size(u, u2, x, k), x.d <= b.lay.rsp, u2 == t.funs[site(t, a).to as int], u2.area matches Some(n) ==> area_right(u, x, b, tv(t, a, site(t, a).area), n),
    ensures bare_apart(t, a, k),
{
    assert forall|y: u64| a.lay.rsp - k.off <= y < a.lay.rsp - k.off + k.n implies !#[trigger] lent(t, a, y) by { if lent(t, a, y) { assert(lent_right(u, x, b, y)); } }
}

/// The places are in its frame, and not lent.
pub proof fn lemma_act_bare(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({ let a = act_of(x, ns, st, b, v); forall|i: int| 0 <= i < site(t, a).bare@.len() ==> bare_apart(t, a, #[trigger] site(t, a).bare@[i]) }),
{
    hide(enters_x);
    let a = act_of(x, ns, st, b, v);
    lemma_bare_nums(t, we, c, x, ns, m, st, b, v, p);
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
    assert forall|i: int| 0 <= i < site(t, a).bare@.len() implies bare_apart(t, a, #[trigger] site(t, a).bare@[i]) by {
        assert(bare_size(t.funs[t.sites[x.t as int].f as int], t.funs[c.f as int], x, site(t, a).bare@[i]));
        lemma_apart_one(t, x, b, a, t.funs[t.sites[x.t as int].f as int], t.funs[c.f as int], site(t, a).bare@[i]);
    }
}

/// The machine has there what the site says.
pub proof fn lemma_bare_now(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), mem_now(ns, b.q, b.lay, b.s0, m.log@, p.s),
    ensures ({ let a = act_of(x, ns, st, b, v); forall|i: int| 0 <= i < site(t, a).bare@.len() ==> bare_held(t, a, p.s.mem, #[trigger] site(t, a).bare@[i]) }),
{
    hide(enters_x);
    let (a, u) = (act_of(x, ns, st, b, v), t.funs[t.sites[x.t as int].f as int]);
    lemma_bare_nums(t, we, c, x, ns, m, st, b, v, p);
    assert forall|i: int| 0 <= i < site(t, a).bare@.len() implies bare_held(t, a, p.s.mem, #[trigger] site(t, a).bare@[i]) by {
        let k = site(t, a).bare@[i];
        assert(bare_size(u, t.funs[c.f as int], x, k));
        assert(bare_same(site(t, a).a.ns@, vars_at(ns, b.q, x.ids@), k, ns, b.q, m.log@)) by { reveal(bares_are); }
        lemma_hole_bytes(ns, b, m, p.s, u, t.funs[c.f as int], x, k);
    }
}

/// In a hole the memory is what the writes say.
proof fn lemma_hole_bytes(ns: Seq<Node>, b: Bk, m: MS, s: crate::state::MState, u: Fun, u2: Fun, x: Ent, k: Slot)
    requires
        mem_now(ns, b.q, b.lay, b.s0, m.log@, s), bare_size(u, u2, x, k), x.d <= b.lay.rsp, b.lay.rsp + 8 <= u64::MAX, b.q.vars[V_RSP as int] == b.lay.rsp,
        forall|z: u64| in_hole(u.hs@, b.lay, z) ==> #[trigger] b.q.may.contains((z, false)),
    ensures le_bytes(lmem(ns, b.q, m.log@), wrap(b.q.vars[V_RSP as int] - k.off), k.n as nat) == le_bytes(s.mem, (b.lay.rsp - k.off) as u64, k.n as nat),
{
    let y = (b.lay.rsp - k.off) as u64;
    let j = choose|j: int| 0 <= j < u.hs@.len() && k.off <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= k.off - k.n;
    assert forall|d: int| 0 <= d < k.n implies lmem(ns, b.q, m.log@)[#[trigger] wrap(y + d)] == s.mem[wrap(y + d)] by {
        let z = wrap(y + d);
        assert(b.lay.rsp - u.hs@[j].off <= z < b.lay.rsp - u.hs@[j].off + u.hs@[j].n);
        assert(in_hole(u.hs@, b.lay, z));
        assert(b.q.may.contains((z, false)));
    }
    crate::mem_run::lemma_le_same(lmem(ns, b.q, m.log@), s.mem, y, k.n as nat);
}

/// No object is there that others may see.
pub proof fn lemma_bare_free(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), crate::eff_abi::mem_rep(b.kn, v.mem, v.l, p.s), b.l0.heap ==> forall|y: u64| #[trigger] on_stack(we, y) ==> !areas(p.s, b.kn.recs, y as int),
    ensures bare_free(t, act_of(x, ns, st, b, v), v.mem, v.l),
{
    hide(crate::eff_abi::mem_rep);
    hide(mir_ok);
    let (a, f) = (act_of(x, ns, st, b, v), t.sites[x.t as int].f as nat);
    let (s, u) = (site(t, a), t.funs[f as int]);
    assert(bares_are(s.a.ns@, vars_at(ns, b.q, x.ids@), s, u, ns, b.q, m, st));
    reveal(bares_are);
    let fs = choose|fs: Seq<Fact>| #[trigger] facts_ok(ns, b.q, fs) && bares_off(ns, fs, s, u, st);
    assert forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) implies !bared(t, a, y) by {
        if bared(t, a, y) {
            let i = choose|i: int| 0 <= i < s.bare@.len() && #[trigger] bare_has(a, s.bare@[i], y);
            let z = s.bare@[i];
            assert(bare_size(u, t.funs[c.f as int], x, z));
            assert(on_stack(we, y));
            if is_block(v.mem, v.l, k) { lemma_lends_block(we, ns, st, b, v, p, k, y); } else {
                assert(crate::ef_sight::pubs_off(ns, spot(z.off, z.n as u64, fs), u.g.stk, st));
                crate::ef_sight::lemma_local_off(t, we, f, ns, spot(z.off, z.n as u64, fs), st, b, v, p, k, y);
            }
        }
    }
}

} // verus!
