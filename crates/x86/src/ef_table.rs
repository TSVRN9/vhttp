//! **The table of the walk, checked, and the walk from all of it** (docs/x86/calls.md §2.4a): what the producer of the cuts proposes is right in itself, the states after the
//! returns are computed here, and `walk_all` goes once from each cut and each return.
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_after::{lemma_takes_ext, rets, site_ok};
use crate::ef_after::{after, Aft};
use crate::ef_arrive::plain_x;
#[cfg(verus_keep_ghost)]
use crate::ef_arrive::entry_ids;
use crate::ef_assign::set_st;
#[cfg(verus_keep_ghost)]
use crate::ef_assign::thm_sets;
#[cfg(verus_keep_ghost)]
use crate::ef_back::mir_sets;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_die::panics;
use crate::ef_die::check_dies;
use crate::ef_end::st_copy;
#[cfg(verus_keep_ghost)]
use crate::ef_end::{lemma_mir_like, st_like};
#[cfg(verus_keep_ghost)]
use crate::ef_proj::lemma_pl_in;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{AB, Pl};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{log_in, wr_in};
use crate::ef_enter::fun_ok_x;
#[cfg(verus_keep_ghost)]
use crate::ef_few::sites_few;
use crate::ef_go::Went;
#[cfg(verus_keep_ghost)]
use crate::ef_inline::count;
use crate::ef_led::*;
#[cfg(verus_keep_ghost)]
use crate::ef_block::Reads;
use crate::ef_reads::Tables;
use crate::ef_ret::Rets;
use crate::ef_routine_x::Rou;
#[cfg(verus_keep_ghost)]
use crate::ef_routine_x::row;
use crate::mem_img::holds_x;
use crate::rt_al::{check_alloc, check_dealloc, check_free};
use crate::rt_code::{exit_code_x, sys6_code_x};
use crate::rt_re::{check_realloc, check_zeroed, ReTab};
#[cfg(verus_keep_ghost)]
use crate::ef_ret::takes;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Pt, Side};
use crate::ef_seg::OUT;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::ef_walk::*;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::lemma_view;
use crate::tv_mx::ms_clone;
use crate::tv_seg::{arena_clone, facts_clone};
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::fit;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use crate::ef_bare::all_fixed;
#[cfg(verus_keep_ghost)]
use crate::ef_led::{led_from, opens};
#[cfg(verus_keep_ghost)]
use crate::ef_raw::{lemma_raised_ext, lemma_raised_like};
#[cfg(verus_keep_ghost)]
use crate::ef_back::mir_puts;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::ef_haul_x::Hc;
#[cfg(verus_keep_ghost)]
use crate::ef_led_haul::hc_ok;
use crate::mem_img::cpy_code_x;
#[cfg(verus_keep_ghost)]
use crate::ef_routine_x::cold_ok;
use vstd::prelude::*;

verus! {

// ---- terms in their arena ----

fn n_ok_x(n: u8) -> (r: bool)
    ensures r ==> n_ok(n),
{
    n == 1 || n == 2 || n == 4 || n == 8
}

fn off_x(hs: &Vec<Hole>, off: u64, n: u8) -> (r: bool)
    ensures r ==> off_holes(hs@, off, n),
{
    if n as u64 > off { return false; }
    let mut j: usize = 0;
    while j < hs.len()
        invariant j <= hs@.len(), n <= off, forall|i: int| 0 <= i < j ==> off - n >= (#[trigger] hs@[i]).off || hs@[i].off - hs@[i].n >= off,
        decreases hs.len() - j,
    {
        let h = &hs[j];
        if !(off - n as u64 >= h.off || (h.off >= h.n && h.off - h.n >= off)) { return false; }
        j += 1;
    }
    true
}

fn log_x(n: usize, log: &Vec<Wr>, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> log_in(ns, log@),
{
    let mut k: usize = 0;
    while k < log.len()
        invariant k <= log@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> wr_in(ns, #[trigger] log@[i]),
        decreases log.len() - k,
    {
        if !(n_ok_x(log[k].n) && log[k].at < n && log[k].t < n) { return false; }
        k += 1;
    }
    true
}

/// The machine's state of a cut has no XMM register.
fn ms_x(n: usize, stk: u64, m: &MS, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> ms_in(ns, stk, *m),
{
    if m.g.len() != 16 || m.x.len() > 0 || !log_x(n, &m.log, Ghost(ns)) { return false; }
    let mut k: usize = 0;
    while k < 16
        invariant k <= 16, m.g@.len() == 16, n == ns.len(), forall|i: int| 0 <= i < k ==> #[trigger] m.g@[i] < ns.len(),
        decreases 16 - k,
    {
        if m.g[k] >= n { return false; }
        k += 1;
    }
    let mut k: usize = 0;
    while k < m.stk.len()
        invariant k <= m.stk@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> slot_in(ns, stk, #[trigger] m.stk@[i]) && off_holes(m.hs@, m.stk@[i].off, m.stk@[i].n),
        decreases m.stk@.len() - k,
    {
        let x = &m.stk[k];
        if !(n_ok_x(x.n) && x.n as u64 <= x.off && x.off <= stk && x.t < n && off_x(&m.hs, x.off, x.n)) { return false; }
        k += 1;
    }
    true
}

fn pk_x(n: usize, p: PK, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r == pk_in(ns, p),
{
    match p { PK::Word(t) => t < n, PK::Own { off, .. } => off < n }
}

fn pl_x(n: usize, p: &SPl, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r == pl_in(ns, *p),
{
    pk_x(n, p.p, Ghost(ns)) && match p.meta { Some(d) => pk_x(n, d, Ghost(ns)), None => true }
}

fn fr_x(n: usize, f: &SFr, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> fr_in(ns, *f),
{
    let mut k: usize = 0;
    while k < f.locs.len()
        invariant k <= f.locs@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> ((#[trigger] f.locs@[i]) matches LK::Pub(t, _, _) ==> t < ns.len()),
        decreases f.locs.len() - k,
    {
        if let LK::Pub(t, _, _) = f.locs[k] { if t >= n { return false; } }
        k += 1;
    }
    match &f.dest { Some(p) => pl_x(n, p, Ghost(ns)), None => true }
}

fn to_x(n: usize, d: &Option<SPl>, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> to_in(ns, *d),
{
    match d { Some(p) => pl_x(n, p, Ghost(ns)), None => true }
}

fn cks_x(n: usize, cs: &Vec<Ck>, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> cks_in(ns, cs@),
{
    let mut k: usize = 0;
    while k < cs.len()
        invariant k <= cs@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> ck_in(ns, #[trigger] cs@[i]),
        decreases cs.len() - k,
    {
        let ok = match cs[k].k { CK::Un | CK::Any => true, CK::Int(t) | CK::Word(t) | CK::Nil(t) => t < n, CK::Own { off, .. } => off < n };
        if !ok { return false; }
        k += 1;
    }
    true
}

fn st_x(n: usize, st: &SSt, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> st_in(ns, *st),
{
    if !log_x(n, &st.log, Ghost(ns)) { return false; }
    let mut k: usize = 0;
    while k < st.frs.len()
        invariant k <= st.frs@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> fr_in(ns, #[trigger] st.frs@[i]),
        decreases st.frs.len() - k,
    {
        if !fr_x(n, &st.frs[k], Ghost(ns)) { return false; }
        k += 1;
    }
    let mut k: usize = 0;
    while k < st.obs.len()
        invariant k <= st.obs@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> cks_in(ns, (#[trigger] st.obs@[i]).cs@),
        decreases st.obs.len() - k,
    {
        if !cks_x(n, &st.obs[k].cs, Ghost(ns)) { return false; }
        k += 1;
    }
    true
}

/// No variable is past those that the cut has.
fn under_x(a: &Arena, z: usize) -> (r: bool)
    ensures r ==> crate::ef_ret::vars_under(a.ns@, z as int),
{
    let mut k: usize = 0;
    while k < a.ns.len()
        invariant k <= a.ns@.len(), forall|i: int| 0 <= i < k ==> ((#[trigger] a.ns@[i]) matches Node::Var(v) ==> v < z),
        decreases a.ns.len() - k,
    {
        if let Node::Var(v) = a.ns[k] { if v >= z { return false; } }
        k += 1;
    }
    true
}

// ---- the rows ----

/// `stop_ok` of a cut, whatever else the table has.
pub fn stop_x(t: &Vec<Fun>, c: &Stop) -> (r: bool)
    ensures r ==> forall|z: Tb| #[trigger] z.funs@ == t@ ==> stop_ok(z, *c),
{
    if c.f >= t.len() { return false; }
    let n = c.a.ns.len();
    let ghost ns = c.a.ns@;
    st_x(n, &c.st, Ghost(ns)) && crate::tv_fun::arena_ok(&c.a) && plain_x(&c.a) && crate::tv_fun::facts_ok_x(n, &c.facts, Ghost(ns)) && crate::ef_cans::rds_x(n, &c.cans, Ghost(ns)) && ms_x(n, t[c.f].g.stk, &c.m, Ghost(ns))
}

/// The locals of MIR's activations are no more than `PER`.
fn few_x(fs: &Vec<SFr>) -> (r: bool)
    ensures r ==> count(fs@) <= PER,
{
    let mut n: usize = 0;
    let mut k: usize = 0;
    proof { reveal_with_fuel(count, 2); }
    while k < fs.len()
        invariant k <= fs@.len(), n == count(fs@.take(k as int)), n <= PER,
        decreases fs.len() - k,
    {
        let l = fs[k].locs.len();
        if l > 0x1_0000 - n { return false; }
        n += l;
        proof { assert(fs@.take(k + 1).drop_last() =~= fs@.take(k as int)); assert(fs@.take(k + 1).last() == fs@[k as int]); }
        k += 1;
    }
    proof { assert(fs@.take(k as int) =~= fs@); }
    true
}

pub fn site_x(t: &Vec<Fun>, s: &Site) -> (r: bool)
    ensures r ==> site_ok(*s) && s.f < t@.len() && s.to < t@.len() && count(s.st.frs@) <= PER && plain(s.a.ns@),
{
    if s.f >= t.len() || s.to >= t.len() || s.nv > 0x1000_0000 { return false; }
    let n = s.a.ns.len();
    let ghost ns = s.a.ns@;
    crate::tv_fun::arena_ok(&s.a) && plain_x(&s.a) && under_x(&s.a, V_CUT + s.nv) && ms_x(n, t[s.f].g.stk, &s.m, Ghost(ns)) && s.area < n && crate::tv_fun::facts_ok_x(n, &s.facts, Ghost(ns)) && crate::ef_cans::rds_x(n, &s.cans, Ghost(ns))
        && s.st.frs.len() > 0 && s.st.log.len() == 0 && st_x(n, &s.st, Ghost(ns)) && to_x(n, &s.dest, Ghost(ns)) && s.st.mark.1 == s.st.obs.len() && few_x(&s.st.frs)
}

/// What `ef_led::ret_ok` says of `y` at the site `s`.
pub open spec fn back_ok(c: Dump, u: Fun, u2: Fun, s: Site, y: Rets) -> bool {
    takes(u, u2, s, y) && forall|w: Side| w.m == *c.m ==> #[trigger] mir_puts(w, y.r.a.ns@, y.r.facts@, y.st0, s.dest, y.rs@, y.r.st)
}

/// What is said of a write says of a copy of the state before it what it says of the state.
proof fn lemma_sets_like(w: Side, ns: Seq<Node>, facts: Seq<Fact>, st0: SSt, z: SSt, d: SPl, cs: Seq<Ck>, st1: SSt)
    requires mir_sets(w, ns, facts, z, d, cs, st1), st_like(st0, z),
    ensures mir_sets(w, ns, facts, st0, d, cs, st1),
{
    reveal(mir_sets);
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #[trigger] mir_ok(ns, st0, b, v, p) && facts_ok(ns, b.q, facts) && #[trigger] pl_ok(v, ns, b.q, d, pl) && #[trigger] cks_ok(v, ns, b.q, cs, bs)
        implies crate::ef_back::sets_at(w, ns, st1, b, p, pl, bs) by { lemma_mir_like(ns, st0, z, b, v, p); assert(mir_ok(ns, z, b, v, p)); }
}

/// **The state after the return to `s`**: what the call leaves, and MIR's write of the result.
pub fn back(c: &Dump, u: &Fun, u2: &Fun, s: &Site) -> (r: Option<Rets>)
    requires cx_ok(*c), site_ok(*s),
    ensures r matches Some(y) ==> back_ok(*c, *u, *u2, *s, y),
{
    let f = after(u, s, u2)?;
    let ghost f0 = f;
    let Aft { a, facts, m, st0, rs, nv, cans } = f;
    let mut a = a;
    let ghost a0 = a;
    if !log_x(a.ns.len(), &m.log, Ghost(a.ns@)) { return None; }
    let st1 = st_copy(&st0);
    proof {
        lemma_like_in(a0.ns@, st0, st1);
        if let Some(d) = s.dest { lemma_pl_in(s.a, a0, d); }
    }
    let ghost g1 = st1;
    let st = match &s.dest { Some(d) => set_st(&mut a, c, st1, d, &rs)?, None => { proof { lemma_ext_refl(a); } st1 } };
    if !plain_x(&a) { return None; }
    let y = Rets { r: Stop { f: s.f, a, facts, m, st, nv, cans }, st0, rs };
    proof {
        let y0 = rets(*s, f0, st);
        assert(takes(*u, *u2, *s, y0));
        lemma_takes_ext(*u, *s, *u2, y0, y);
        assert forall|w: Side| w.m == *c.m implies #[trigger] mir_puts(w, y.r.a.ns@, y.r.facts@, y.st0, s.dest, y.rs@, y.r.st) by {
            reveal(crate::ef_back::mir_puts);
            if let Some(d) = s.dest {
                thm_sets(w, a0, a, facts@, g1, d, rs@, st);
                lemma_sets_like(w, a.ns@, facts@, st0, g1, d, rs@, st);
            } else {
                assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a.ns@, st0, b, v, p) implies mir_ok(a.ns@, st, b, v, p) by { lemma_mir_like(a.ns@, st0, g1, b, v, p); }
            }
        }
    }
    Some(y)
}

/// Which row of the table is refused.
#[derive(Clone, Copy)]
pub enum Bad { Fun(usize), Rom(usize), Site(usize), Back(usize), Cut(usize), Routine(usize), Leaf(usize), Haul(usize), Die }

/// The regions of each function are words of the image.
fn roms_x(img: &Image, t: &Vec<Fun>) -> (r: Option<usize>)
    ensures r is None ==> crate::tv_rom::segs_apart(*img) && forall|k: int| 0 <= k < t@.len() ==> all_fixed(*img, (#[trigger] t@[k]).g.gs@),
{
    if !crate::mem_img::img_ok_x(img) { return Some(0); }
    proof { assert(crate::tv_rom::segs_apart(*img)) by { reveal(crate::mem_img::img_ok); } }
    let mut k: usize = 0;
    while k < t.len()
        invariant k <= t@.len(), crate::tv_rom::segs_apart(*img), forall|j: int| 0 <= j < k ==> all_fixed(*img, (#[trigger] t@[j]).g.gs@),
        decreases t.len() - k,
    {
        if !crate::ef_bare::words_x(img, &t[k].g.gs) { return Some(k); }
        k += 1;
    }
    None
}

fn funs_x(t: &Vec<Fun>) -> (r: Option<usize>)
    ensures r is None ==> forall|k: int| 0 <= k < t@.len() ==> fun_ok(#[trigger] t@[k]),
{
    let mut k: usize = 0;
    while k < t.len()
        invariant k <= t@.len(), forall|j: int| 0 <= j < k ==> fun_ok(#[trigger] t@[j]),
        decreases t.len() - k,
    {
        if !fun_ok_x(&t[k]) { return Some(k); }
        k += 1;
    }
    None
}

fn cuts_x(t: &Vec<Fun>, cs: &Vec<Stop>) -> (r: Option<usize>)
    ensures r is None ==> forall|k: int, z: Tb| 0 <= k < cs@.len() && z.funs@ == t@ ==> #[trigger] stop_ok(z, cs@[k]),
{
    let mut k: usize = 0;
    while k < cs.len()
        invariant k <= cs@.len(), forall|j: int, z: Tb| 0 <= j < k && z.funs@ == t@ ==> #[trigger] stop_ok(z, cs@[j]),
        decreases cs.len() - k,
    {
        if !stop_x(t, &cs[k]) { return Some(k); }
        k += 1;
    }
    None
}

/// What the row of a call and the state after its return have to be.
pub open spec fn row_ok(c: Dump, t: Seq<Fun>, s: Site, o: Option<Rets>) -> bool {
    &&& site_ok(s) && s.f < t.len() && s.to < t.len() && count(s.st.frs@) <= PER && plain(s.a.ns@)
    &&& o matches Some(y) ==> back_ok(c, t[s.f as int], t[s.to as int], s, y)
}

fn listed(ks: &Vec<usize>, k: usize) -> bool {
    let mut i: usize = 0;
    while i < ks.len()
        decreases ks.len() - i,
    {
        if ks[i] == k { return true; }
        i += 1;
    }
    false
}

pub fn backs(c: &Dump, t: &Vec<Fun>, ss: &Vec<Site>, skip: &Vec<usize>) -> (r: Result<Vec<Option<Rets>>, Bad>)
    requires cx_ok(*c),
    ensures r matches Ok(o) ==> o@.len() == ss@.len() && forall|k: int| 0 <= k < o@.len() ==> row_ok(*c, t@, ss@[k], #[trigger] o@[k]),
{
    let mut o: Vec<Option<Rets>> = Vec::new();
    while o.len() < ss.len()
        invariant cx_ok(*c), o@.len() <= ss@.len(), forall|k: int| 0 <= k < o@.len() ==> row_ok(*c, t@, ss@[k], #[trigger] o@[k]),
        decreases ss.len() - o.len(),
    {
        let k = o.len();
        let s = &ss[k];
        if !site_x(t, s) { return Err(Bad::Site(k)); }
        if t[s.to].never || listed(skip, k) { o.push(None); } else {
            match back(c, &t[s.f], &t[s.to], s) { Some(y) => o.push(Some(y)), None => return Err(Bad::Back(k)) }
        }
    }
    Ok(o)
}

/// The routine `r` is at `pc`.
fn row_x(img: &Image, re: &ReTab, r: &Rou, pc: u64) -> (o: bool)
    ensures o ==> row(*img, *re, *r, pc),
{
    match r {
        Rou::Alloc => check_alloc(img, re, pc),
        Rou::Dealloc => check_dealloc(img, re, pc),
        Rou::Free { recs } => *recs == re.recs && check_free(img, re, pc),
        Rou::Zeroed { y } => match check_zeroed(img, re, pc) { Some(b) => b == *y, None => false },
        Rou::Realloc { y } => match check_realloc(img, re, pc) { Some(b) => b.0 == y.0 && b.1 == y.1 && b.2 == y.2, None => false },
        Rou::Sys { .. } => { let c = sys6_code_x(); holds_x(img, pc, &c) },
        Rou::Exit => { let c = exit_code_x(); holds_x(img, pc, &c) },
    }
}

fn rows_x(img: &Image, re: &ReTab, rts: &Vec<(Rou, u64)>) -> (r: Option<usize>)
    ensures r is None ==> forall|k: int| 0 <= k < rts@.len() ==> row(*img, *re, (#[trigger] rts@[k]).0, rts@[k].1),
{
    let mut k: usize = 0;
    while k < rts.len()
        invariant k <= rts@.len(), forall|j: int| 0 <= j < k ==> row(*img, *re, (#[trigger] rts@[j]).0, rts@[j].1),
        decreases rts.len() - k,
    {
        if !row_x(img, re, &rts[k].0, rts[k].1) { return Some(k); }
        k += 1;
    }
    None
}

/// The two are calls of one routine.
fn one_routine(a: &Rou, b: &Rou) -> (r: bool)
    ensures r ==> forall|img: Image, re: ReTab, pc: u64| #[trigger] row(img, re, *a, pc) == row(img, re, *b, pc),
{
    match (a, b) {
        (Rou::Alloc, Rou::Alloc) | (Rou::Dealloc, Rou::Dealloc) | (Rou::Sys { .. }, Rou::Sys { .. }) | (Rou::Exit, Rou::Exit) => true,
        (Rou::Zeroed { y }, Rou::Zeroed { y: z }) => *y == *z,
        (Rou::Free { recs }, Rou::Free { recs: z }) => *recs == *z,
        (Rou::Realloc { y }, Rou::Realloc { y: z }) => y.0 == z.0 && y.1 == z.1 && y.2 == z.2,
        _ => false,
    }
}

fn cold_x(r: &Rou) -> (o: bool)
    ensures o == cold_ok(*r),
{
    matches!(r, Rou::Sys { .. } | Rou::Exit)
}

/// A call of a routine that `rts` has.
fn lc_x(img: &Image, re: &ReTab, rts: &Vec<(Rou, u64)>, t: &Vec<Fun>, cs: &Vec<Stop>, l: &Lc, up: bool) -> (r: bool)
    requires forall|k: int| 0 <= k < rts@.len() ==> row(*img, *re, (#[trigger] rts@[k]).0, rts@[k].1),
    ensures r ==> forall|z: Wk| z.t.funs@ == t@ && z.t.cuts@ == cs@ && *z.img == *img && z.re == *re && z.up == up ==> #[trigger] lc_ok(z, *l),
{
    let c1 = &l.y.c1;
    if !up && !cold_x(&l.r) { return false; }
    if !stop_x(t, &l.c0) || !stop_x(t, c1) || c1.f != l.c0.f || l.to >= cs.len() || !pl_x(c1.a.ns.len(), &l.y.d1, Ghost(c1.a.ns@)) { return false; }
    let mut k: usize = 0;
    while k < rts.len()
        invariant
            up || cold_ok(l.r), forall|j: int| 0 <= j < rts@.len() ==> row(*img, *re, (#[trigger] rts@[j]).0, rts@[j].1), *c1 == l.y.c1, l.to < cs@.len(), pl_in(c1.a.ns@, l.y.d1), c1.f == l.c0.f,
            forall|z: Tb| #[trigger] z.funs@ == t@ ==> stop_ok(z, l.c0) && stop_ok(z, *c1),
        decreases rts.len() - k,
    {
        if rts[k].1 == l.c0.m.pc && one_routine(&rts[k].0, &l.r) {
            proof { assert(row(*img, *re, rts@[k as int].0, rts@[k as int].1)); }
            return true;
        }
        k += 1;
    }
    false
}

fn leafs_x(img: &Image, re: &ReTab, rts: &Vec<(Rou, u64)>, t: &Vec<Fun>, cs: &Vec<Stop>, ls: &Vec<Lc>, up: bool) -> (r: Option<usize>)
    requires forall|k: int| 0 <= k < rts@.len() ==> row(*img, *re, (#[trigger] rts@[k]).0, rts@[k].1),
    ensures r is None ==> forall|k: int, z: Wk| 0 <= k < ls@.len() && z.t.funs@ == t@ && z.t.cuts@ == cs@ && *z.img == *img && z.re == *re && z.up == up ==> #[trigger] lc_ok(z, ls@[k]),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant
            k <= ls@.len(), forall|j: int| 0 <= j < rts@.len() ==> row(*img, *re, (#[trigger] rts@[j]).0, rts@[j].1),
            forall|j: int, z: Wk| 0 <= j < k && z.t.funs@ == t@ && z.t.cuts@ == cs@ && *z.img == *img && z.re == *re && z.up == up ==> #[trigger] lc_ok(z, ls@[j]),
        decreases ls.len() - k,
    {
        if !lc_x(img, re, rts, t, cs, &ls[k], up) { return Some(k); }
        k += 1;
    }
    None
}

/// A copy whose routine has the code of `memcpy`.
fn hc_x(img: &Image, t: &Vec<Fun>, cs: &Vec<Stop>, l: &Hc, up: bool) -> (r: bool)
    ensures r ==> forall|z: Wk| z.t.funs@ == t@ && z.t.cuts@ == cs@ && *z.img == *img && z.up == up ==> #[trigger] hc_ok(z, *l),
{
    let c = cpy_code_x();
    up && stop_x(t, &l.c0) && stop_x(t, &l.c1) && l.c1.f == l.c0.f && l.to < cs.len() && holds_x(img, l.c0.m.pc, &c)
}

fn hauls_x(img: &Image, t: &Vec<Fun>, cs: &Vec<Stop>, ls: &Vec<Hc>, up: bool) -> (r: Option<usize>)
    ensures r is None ==> forall|k: int, z: Wk| 0 <= k < ls@.len() && z.t.funs@ == t@ && z.t.cuts@ == cs@ && *z.img == *img && z.up == up ==> #[trigger] hc_ok(z, ls@[k]),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), forall|j: int, z: Wk| 0 <= j < k && z.t.funs@ == t@ && z.t.cuts@ == cs@ && *z.img == *img && z.up == up ==> #[trigger] hc_ok(z, ls@[j]),
        decreases ls.len() - k,
    {
        if !hc_x(img, t, cs, &ls[k], up) { return Some(k); }
        k += 1;
    }
    None
}

/// **The table, checked.** `re`, `rts`: where the runtime is. `dies`: entries of the panic code, in an order in which each one's runs end in those before it; `fuel`: the steps of `check_dies`.
/// `up`: the allocator is set up; `idle`: the place that nothing goes on from; `skip`: the calls of functions that belong to another table, so that no return is awaited there.
pub fn table<'a, 'b>(c: Dump<'a>, rd: &'b Tables, img: &'b Image, funs: &'b Vec<Fun>, sites: &'b Vec<Site>, cuts: Vec<Stop>, leafs: Vec<Lc>, hauls: Vec<Hc>, re: ReTab, rts: Vec<(Rou, u64)>, dies: Vec<u64>, up: bool, idle: Option<usize>,
    skip: &Vec<usize>, fuel: u64) -> (r: Result<Wk<'a, 'b>, Bad>)
    requires cx_ok(c), fit(*c.m), rd.ok(c),
    ensures r matches Ok(z) ==> z_ok(z) && z.c == c && z.rd == rd && z.img == img && z.t.funs@ == funs@ && z.t.sites@ == sites@ && z.t.cuts@ == cuts@ && z.up == up && z.idle == idle && z.re == re,
{
    if let Some(k) = funs_x(funs) { return Err(Bad::Fun(k)); }
    if let Some(k) = roms_x(img, funs) { return Err(Bad::Rom(k)); }
    if let Some(k) = cuts_x(funs, &cuts) { return Err(Bad::Cut(k)); }
    let rets = match backs(&c, funs, sites, skip) { Ok(o) => o, Err(e) => return Err(e) };
    if let Some(k) = rows_x(img, &re, &rts) { return Err(Bad::Routine(k)); }
    if let Some(k) = leafs_x(img, &re, &rts, funs, &cuts, &leafs, up) { return Err(Bad::Leaf(k)); }
    if let Some(k) = hauls_x(img, funs, &cuts, &hauls, up) { return Err(Bad::Haul(k)); }
    if !check_dies(img, &dies, fuel) { return Err(Bad::Die); }
    let z = Wk { c, rd, img, re, rts, t: Tb { funs, sites, cuts, rets, leafs, hauls, dies }, up, idle };
    proof {
        assert(sites_few(tab(z.t))) by { assert forall|k: int| 0 <= k < z.t.sites@.len() implies count((#[trigger] z.t.sites@[k]).st.frs@) <= PER by { assert(row_ok(c, funs@, sites@[k], rets@[k])); } }
        assert(tb_ok(z)) by {
            assert forall|k: int| 0 <= k < z.t.rets@.len() implies #[trigger] ret_ok(z, k) by { assert(row_ok(c, funs@, sites@[k], rets@[k])); }
            reveal(tb_ok);
        }
        assert forall|k: int| 0 <= k < z.t.sites@.len() implies site_in(z.t, #[trigger] z.t.sites@[k]) by { assert(row_ok(c, funs@, sites@[k], rets@[k])); }
        reveal(z_ok);
    }
    Ok(z)
}

// ---- the walks ----

/// The entry's variables, as terms.
pub fn entry(a: &mut Arena) -> (r: Vec<usize>)
    requires old(a).wf(),
    ensures grown(*old(a), *final(a)), entry_ids(final(a).ns@, r@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut bs: Vec<usize> = Vec::new();
    while bs.len() < V_CUT
        invariant grown(a0, *a), bs@.len() <= V_CUT, forall|k: int| 0 <= k < bs@.len() ==> (#[trigger] bs@[k]) < a.ns@.len() && a.ns@[bs@[k] as int] == Node::Var(k as usize),
        decreases V_CUT - bs.len(),
    {
        let ghost a1 = *a;
        let t = intern(a, Node::Var(bs.len()));
        proof { lemma_ext_trans(a0, a1, *a); }
        bs.push(t);
    }
    bs
}

/// The facts of a cut, with those that every piece in the code of the function has from its beginning.
fn opening(z: &Wk, f: usize, a: &mut Arena, bs: &Vec<usize>, facts: &Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), f < z.t.funs@.len(), facts_in(old(a).ns@, facts@), entry_ids(old(a).ns@, bs@),
    ensures
        grown(*old(a), *final(a)), facts_in(final(a).ns@, r@), entry_ids(final(a).ns@, bs@),
        forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, f as nat, b) && crate::ef_seg::pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(final(a).ns@, b.q, facts@) ==> facts_ok(final(a).ns@, b.q, r@),
{
    let ghost a0 = *a;
    let f1 = lent_facts(z, f, a, bs, facts);
    let ghost a1 = *a;
    let r = off_frame(z, f, a, bs, f1);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_entry_ext(a1, *a, bs@);
        crate::tv_cut::lemma_facts_ext(a0, a1, facts@);
        crate::tv_cut::lemma_facts_ext(a0, *a, facts@);
        assert forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, f as nat, b) && crate::ef_seg::pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(a.ns@, b.q, facts@) implies facts_ok(a.ns@, b.q, r@) by { assert(facts_ok(a0.ns@, b.q, facts@)); assert(facts_ok(a1.ns@, b.q, facts@)); }
    }
    r
}

/// **The area lent for the result is off the frame**, as facts of the form of `ef_apart`: a store to it does not meet what lies in a hole of the frame.
fn off_frame(z: &Wk, f: usize, a: &mut Arena, bs: &Vec<usize>, facts: Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), f < z.t.funs@.len(), facts_in(old(a).ns@, facts@), entry_ids(old(a).ns@, bs@),
    ensures
        grown(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, f as nat, b) && crate::ef_seg::pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(old(a).ns@, b.q, facts@) ==> facts_ok(final(a).ns@, b.q, r@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let u = &z.t.funs[f];
    let n = match u.area { Some(n) => n, None => return facts };
    let stk = u.g.stk;
    if n == 0 || u.hs.len() == 0 || stk > 0xffff_ffff { return facts; }
    let (sp, x) = (bs[V_RSP], bs[V_GPR + 7]);
    let mut r = facts;
    let low = bin_c(a, Op::Add, sp, 0u64.wrapping_sub(stk), 8);
    let ghost a1 = *a;
    let kn = konst(a, n);
    let ghost a2 = *a;
    let kh = konst(a, stk + 8);
    let ghost a3 = *a;
    let d = intern(a, Node::Bin(Op::Sub, low, x));
    let ghost a4 = *a;
    let l = intern(a, Node::Bin(Op::Lt, d, kn));
    let ghost a5 = *a;
    let e = intern(a, Node::Bin(Op::Sub, x, low));
    let ghost a6 = *a;
    let m = intern(a, Node::Bin(Op::Lt, e, kh));
    r.push(Fact { t: l, v: 0 });
    r.push(Fact { t: m, v: 0 });
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a0, a4, a5);
        lemma_ext_trans(a0, a5, a6);
        lemma_ext_trans(a0, a6, *a);
        lemma_ext_trans(a5, a6, *a);
        lemma_ext_trans(a4, a5, *a);
        lemma_ext_trans(a3, a4, *a);
        lemma_ext_trans(a2, a3, *a);
        lemma_ext_trans(a1, a2, *a);
        crate::tv_cut::lemma_facts_ext(a0, *a, facts@);
        let ns = a.ns@;
        assert(ns[d as int] == Node::Bin(Op::Sub, low, x) && ns[l as int] == Node::Bin(Op::Lt, d, kn) && ns[e as int] == Node::Bin(Op::Sub, x, low) && ns[m as int] == Node::Bin(Op::Lt, e, kh));
        lemma_node_bin(*a, d, Op::Sub, low, x);
        lemma_node_bin(*a, l, Op::Lt, d, kn);
        lemma_node_bin(*a, e, Op::Sub, x, low);
        lemma_node_bin(*a, m, Op::Lt, e, kh);
        assert forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, f as nat, b) && crate::ef_seg::pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(a0.ns@, b.q, facts@) implies facts_ok(ns, b.q, r@) by {
            let q = b.q;
            let (vx, vs) = (q.vars[V_GPR + 7], q.vars[V_RSP as int]);
            lemma_area_off(tab(z.t), we, f as nat, b, n);
            assert(val(a0.ns@, q, x) == vx && val(a0.ns@, q, sp) == vs);
            assert(val(a1.ns@, q, low) == vs - stk) by { assert(wrap(vs + (0u64 - stk + 0x1_0000_0000_0000_0000)) == vs - stk); }
            lemma_ext_val(a1, *a, q, low);
            lemma_ext_val(a0, *a, q, x);
            lemma_ext_val(a2, *a, q, kn);
            lemma_ext_val(a3, *a, q, kh);
            assert(val(ns, q, d) == wrap(vs - stk - vx) && val(ns, q, e) == wrap(vx - (vs - stk)));
            assert(wrap(vs - stk - vx) >= n && wrap(vx - (vs - stk)) >= stk + 8);
            assert(val(ns, q, l) == 0 && val(ns, q, m) == 0);
            assert(facts_ok(ns, q, facts@));
            assert forall|j: int| 0 <= j < r@.len() implies val(ns, q, (#[trigger] r@[j]).t) == r@[j].v by { if j < facts@.len() { assert(r@[j] == facts@[j]); } }
        }
    }
    r
}

/// The area lies above the return address.
proof fn lemma_area_off(t: Tab, we: We, f: nat, b: Bk, n: u64)
    requires begun(t, we, f, b), crate::ef_seg::pinned(b), t.funs[f as int].area == Some(n), n > 0,
    ensures t.funs[f as int].g.stk <= b.q.vars[V_RSP as int], b.q.vars[V_GPR + 7] >= b.q.vars[V_RSP as int] + 8, b.q.vars[V_GPR + 7] + n <= u64::MAX,
{
    reveal(begun);
    reveal(crate::ef_seg::pinned);
    reveal(crate::ef_cut::stands);
    assert(b.lent.contains(b.q.vars[V_GPR + 7]));
}

/// What a piece may do from its beginning: read and write the area lent to the function for its result.
fn lent_facts(z: &Wk, f: usize, a: &mut Arena, bs: &Vec<usize>, facts: &Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), f < z.t.funs@.len(), facts_in(old(a).ns@, facts@), entry_ids(old(a).ns@, bs@),
    ensures
        grown(*old(a), *final(a)), facts_in(final(a).ns@, r@), entry_ids(final(a).ns@, bs@),
        forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, f as nat, b) && b.q.vars.len() >= V_CUT && facts_ok(final(a).ns@, b.q, facts@) ==> facts_ok(final(a).ns@, b.q, r@),
{
    let ghost a0 = *a;
    let mut r = facts_clone(facts);
    proof { lemma_ext_refl(*a); }
    let n = match z.t.funs[f].area { Some(n) => n, None => return r };
    let x = bs[V_GPR + 7];
    let k = konst(a, n);
    let ghost a1 = *a;
    let t = intern(a, Node::Can(false, x, k));
    let ghost a2 = *a;
    let u = intern(a, Node::Can(true, x, k));
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        crate::tv_cut::lemma_facts_ext(a0, *a, facts@);
    }
    r.push(Fact { t, v: 1 });
    r.push(Fact { t: u, v: 1 });
    proof {
        let ns = a.ns@;
        assert forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, f as nat, b) && b.q.vars.len() >= V_CUT && facts_ok(ns, b.q, facts@) implies facts_ok(ns, b.q, r@) by {
            lemma_area_can(tab(z.t), we, f as nat, b, n);
            lemma_ext_val(a1, *a, b.q, k);
            lemma_ext_val(a2, *a, b.q, t);
            assert(ns[x as int] == Node::Var((V_GPR + 7) as usize));
            assert(val(ns, b.q, x) == b.q.vars[V_GPR + 7]);
            assert(val(ns, b.q, t) == 1 && val(ns, b.q, u) == 1);
            assert forall|j: int| 0 <= j < r@.len() implies val(ns, b.q, (#[trigger] r@[j]).t) == r@[j].v by { if j < facts@.len() { assert(r@[j] == facts@[j]); } }
        }
    }
    r
}

/// The area lent may be read and written.
proof fn lemma_area_can(t: Tab, we: We, f: nat, b: Bk, n: u64)
    requires begun(t, we, f, b), t.funs[f as int].area == Some(n),
    ensures may_at(b.q.may, b.q.vars[V_GPR + 7], n, false), may_at(b.q.may, b.q.vars[V_GPR + 7], n, true),
{
    reveal(begun);
    reveal(crate::ef_cut::stands);
    let x = b.q.vars[V_GPR + 7];
    assert forall|y: u64| x <= y < x + n implies #[trigger] b.q.may.contains((y, false)) by { assert(b.lent.contains(y)); }
    assert forall|y: u64| x <= y < x + n implies #[trigger] b.q.may.contains((y, true)) by { assert(b.lent.contains(y)); }
}

pub proof fn lemma_entry_ext(a: Arena, b: Arena, bs: Seq<usize>)
    requires ext(a, b), entry_ids(a.ns@, bs),
    ensures entry_ids(b.ns@, bs),
{
    lemma_ext(a, b);
}

/// The walk from one place of the relation.
pub fn walk_one(z: &Wk, c: &Stop, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z),
    ensures r ==> led_from(*z, *c),
{
    if !stop_x(&z.t.funs, c) { return false; }
    assert(stop_ok(z.t, *c));
    let mut a = arena_clone(&c.a);
    let ghost a0 = a;
    let bs = entry(&mut a);
    let ghost ae = a;
    let ghost stk = z.t.funs@[c.f as int].g.stk;
    let m = ms_clone(&c.m, c.m.pc);
    let ghost mc = m;
    proof { crate::tv_cut::lemma_ms_ext(a0, ae, stk, c.m); lemma_view(ae.ns@, stk, c.m, m); }
    let m = crate::ef_raw::raise(&mut a, z.t.funs[c.f].g.stk, m, bs[V_RSP], &z.t.funs[c.f].raws);
    let ghost a1 = a;
    proof { lemma_ext_trans(a0, ae, a1); lemma_entry_ext(ae, a1, bs@); lemma_raised_like(a1.ns@, stk, c.m, mc, m); }
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, c.facts@); }
    let f1 = crate::ef_cans::rds_open(Ghost(c.a), &c.cans, &mut a, &c.facts);
    let ghost a3 = a;
    let f2 = opening(z, c.f, &mut a, &bs, &f1);
    let ghost a4 = a;
    let facts = crate::ef_holes::hole_facts_x(Ghost(tab(z.t)), Ghost(c.f as nat), &z.t.funs[c.f], &mut a, &f2);
    let ghost (a2, gf) = (a, facts@);
    proof {
        assert forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, c.f as nat, b) && crate::ef_seg::pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(a2.ns@, b.q, f1@) implies facts_ok(a2.ns@, b.q, gf) by {
            crate::tv_cut::lemma_facts_ext(a3, a4, f1@);
            crate::tv_cut::lemma_facts_ext(a3, a2, f1@);
            crate::tv_cut::lemma_facts_ext(a4, a2, f2@);
            assert(facts_ok(a3.ns@, b.q, f1@));
            assert(facts_ok(a4.ns@, b.q, f1@));
            assert(facts_ok(a4.ns@, b.q, f2@));
            reveal(crate::ef_holes::hole_facts);
        }
    }
    proof { lemma_ext_trans(a3, a4, a2); lemma_ext_trans(a1, a3, a2); lemma_ext_trans(a0, a1, a2); }
    let st = st_copy(&c.st);
    let ghost (gm, gs) = (m, st);
    let h = Went { mir: false, mach: m.pc == OUT };
    proof {
        crate::tv_cut::lemma_ms_ext(a1, a2, stk, m);
        lemma_raised_ext(a1, a2, stk, c.m, m);
        assert(m.pc == c.m.pc) by { reveal(crate::ef_raw::raised); }
        lemma_st_ext(a0, a2, arbitrary(), arbitrary(), c.st, arbitrary());
        lemma_like_in(a2.ns@, c.st, st);
    }
    let ok = walk_lives(z, c.f, &bs, &mut a, facts, m, st, h, fuel, lg);
    proof {
        if ok {
            lemma_led_like(*z, c.f as nat, a2.ns@, gf, gm, c.st, gm, gs, h);
            lemma_led_begun(*z, c.f as nat, a2.ns@, f1@, gf, gm, c.st, h);
            assert forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, c.facts@) && crate::ef_cans::rds_ok(c.a.ns@, q, c.cans@, q) implies facts_ok(a2.ns@, q, f1@) by {
                crate::tv_cut::lemma_facts_ext(a0, a2, c.facts@);
                crate::tv_cut::lemma_facts_ext(a0, a3, c.facts@);
                crate::tv_cut::lemma_facts_ext(a3, a2, f1@);
                assert(facts_ok(a3.ns@, q, c.facts@));
            }
            assert(opens(*z, *c, a2, f1@, gm));
        }
    }
    ok
}

/// The walk, with what is known of the locals that live (`ef_ahead::alive_x`).
fn walk_lives(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: Vec<Fact>, m: MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, m, st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, m, st, h),
{
    let ghost (a0, m0, s0) = (*a, m, st);
    proof { reveal(z_ok); }
    let f1 = crate::ef_ahead::alive_x(a, &facts, &st);
    let ghost (a1, g1) = (*a, f1@);
    proof { lemma_node_ext(*z, f, bs@, a0, a1, facts@, m, st); }
    let ok = walk(z, f, bs, a, f1, m, st, h, fuel, lg);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if ok { crate::ef_ahead::thm_led_ahead(*z, f as nat, a0, a1, facts@, g1, m0, s0, h); }
    }
    ok
}

fn is_idle(z: &Wk, i: u64) -> (r: bool)
    ensures r == idles(*z, i as int),
{
    match z.idle { Some(k) => k as u64 == i, None => false }
}

fn is_idle_ret(z: &Wk, k: usize) -> (r: bool)
    ensures r == idles(*z, z.t.cuts@.len() + k),
{
    match z.idle { Some(j) => j >= z.t.cuts.len() && j - z.t.cuts.len() == k, None => false }
}

pub open spec fn no_out(t: Tb) -> bool { forall|i: int| #[trigger] stop_at(t, i) matches Some(c) ==> c.m.pc != OUT }

/// The machine may have returned already at a place of the table.
fn outs(t: &Tb) -> (r: bool)
    ensures !r ==> no_out(*t),
{
    let mut i: usize = 0;
    while i < t.cuts.len()
        invariant i <= t.cuts@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] t.cuts@[j]).m.pc != OUT,
        decreases t.cuts.len() - i,
    {
        if t.cuts[i].m.pc == OUT { return true; }
        i += 1;
    }
    let mut k: usize = 0;
    while k < t.rets.len()
        invariant k <= t.rets@.len(), forall|j: int| 0 <= j < k ==> (#[trigger] t.rets@[j] matches Some(y) ==> y.r.m.pc != OUT),
        decreases t.rets.len() - k,
    {
        if let Some(y) = &t.rets[k] { if y.r.m.pc == OUT { return true; } }
        k += 1;
    }
    proof {
        assert forall|i: int| #[trigger] stop_at(*t, i) matches Some(c) implies stop_at(*t, i)->Some_0.m.pc != OUT by {
            if 0 <= i < t.cuts@.len() { assert(t.cuts@[i].m.pc != OUT); } else { assert(t.rets@[i - t.cuts@.len()] is Some); }
        }
    }
    false
}

/// **The walk from every cut and every return**, the idle one apart. Each may look at `each` nodes, and go `fuel` deep.
pub fn walk_all(z: &Wk, fuel: u64, each: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z),
    ensures r ==> all_led(*z),
{
    let mut ok = z.idle.is_none() || !outs(&z.t);
    let mut i: usize = 0;
    while i < z.t.cuts.len()
        invariant i <= z.t.cuts@.len(), z_ok(*z), ok && z.idle is Some ==> no_out(z.t), ok ==> forall|j: int| 0 <= j < i ==> idles(*z, j) || from_ok(*z, #[trigger] stop_at(z.t, j)),
        decreases z.t.cuts.len() - i,
    {
        lg.left = each;
        if !is_idle(z, i as u64) && !walk_one(z, &z.t.cuts[i], fuel, lg) { ok = false; }
        i += 1;
    }
    let mut k: usize = 0;
    while k < z.t.rets.len()
        invariant k <= z.t.rets@.len(), z_ok(*z), ok && z.idle is Some ==> no_out(z.t), ok ==> forall|j: int| 0 <= j < z.t.cuts@.len() + k ==> idles(*z, j) || from_ok(*z, #[trigger] stop_at(z.t, j)),
        decreases z.t.rets.len() - k,
    {
        lg.left = each;
        if let Some(y) = &z.t.rets[k] { if !is_idle_ret(z, k) && !walk_one(z, &y.r, fuel, lg) { ok = false; } }
        k += 1;
    }
    proof {
        if ok {
            assert forall|j: int| 0 <= j < z.t.cuts@.len() + z.t.rets@.len() && !idles(*z, j) implies (#[trigger] stop_at(z.t, j) matches Some(c) ==> led_from(*z, c)) by {
                assert(from_ok(*z, stop_at(z.t, j)));
            }
        }
    }
    ok
}

pub open spec fn from_ok(z: Wk, o: Option<Stop>) -> bool { o matches Some(c) ==> led_from(z, c) }

} // verus!
