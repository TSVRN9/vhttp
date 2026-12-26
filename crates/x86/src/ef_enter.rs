//! **The check of a call** (docs/x86/calls.md §2.4): `ef_call::calls` decided for a node of a piece, which is at the callee's first instruction, with MIR's activation for it on top. It
//! may refuse a node that is at a call.
use crate::ef_act::*;
use crate::ef_area::*;
use crate::ef_bare::*;
use crate::ef_arrive::*;
use crate::ef_call::*;
use crate::ef_cut::*;
use crate::ef_join::*;
#[cfg(verus_keep_ghost)]
use crate::ef_logs::lit;
use crate::ef_logs::logs_same;
use crate::ef_seg::OUT;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
use crate::tv_cut::IDEPTH;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::valn;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_ret::x_off;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cans::rds_are;
use vstd::prelude::*;

verus! {

// ---- numbers ----

pub fn inside_x(u: &Fun, d: u64, off: u64, n: u64) -> (r: bool)
    ensures r ==> inside(*u, d, off, n),
{
    if n > off || off > d || d - off < 8 { return false; }
    let mut j: usize = 0;
    while j < u.hs.len()
        invariant j <= u.hs@.len(), n <= off, forall|i: int| 0 <= i < j ==> off - n >= (#[trigger] u.hs@[i]).off || u.hs@[i].off - u.hs@[i].n >= off,
        decreases u.hs@.len() - j,
    {
        let h = &u.hs[j];
        if !(off - n >= h.off || (h.n <= h.off && h.off - h.n >= off)) { return false; }
        j += 1;
    }
    true
}

pub fn fun_ok_x(u: &Fun) -> (r: bool)
    ensures r ==> fun_ok(*u),
{
    if !crate::ef_bare::no_x_x(&u.g.gs) { return false; }
    if u.g.up != 0 || u.g.stk > u.need || (u.area.is_none() && u.sees) || (u.still && u.area.is_some()) { return false; }
    let mut j: usize = 0;
    while j < u.hs.len()
        invariant j <= u.hs@.len(), forall|i: int| 0 <= i < j ==> (#[trigger] u.hs@[i]).n <= u.hs@[i].off <= u.g.stk,
        decreases u.hs@.len() - j,
    {
        if u.hs[j].n > u.hs[j].off || u.hs[j].off > u.g.stk { return false; }
        j += 1;
    }
    proof { reveal(fun_ok); }
    true
}

pub fn area_in_x(u: &Fun, d: u64, ar: &Place, k: u64) -> (r: bool)
    ensures r ==> area_in(*u, d, *ar, k),
{
    match ar { Place::Frame(o) => k <= *o && *o <= u64::MAX - 8 && *o + 8 <= d, Place::Lent(e) => !u.sees && match u.area { Some(k0) => *e <= k0 && k <= k0 - *e, None => false } }
}

fn under(u: &Fun, d: u64) -> (r: bool)
    ensures r ==> forall|j: int| 0 <= j < u.hs@.len() ==> (#[trigger] u.hs@[j]).off + 8 <= d,
{
    let mut j: usize = 0;
    while j < u.hs.len()
        invariant j <= u.hs@.len(), forall|i: int| 0 <= i < j ==> (#[trigger] u.hs@[i]).off + 8 <= d,
        decreases u.hs@.len() - j,
    {
        if d < 8 || u.hs[j].off > d - 8 { return false; }
        j += 1;
    }
    true
}

pub open spec fn site_slots(u: Fun, s: Site, x: Ent) -> bool { forall|k: int| 0 <= k < s.m.stk@.len() ==> n_ok((#[trigger] s.m.stk@[k]).n) && inside(u, x.d, s.m.stk@[k].off, s.m.stk@[k].n as u64) }

pub fn site_slots_x(u: &Fun, s: &Site, x: &Ent) -> (r: bool)
    ensures r ==> site_slots(*u, *s, *x),
{
    let mut j: usize = 0;
    while j < s.m.stk.len()
        invariant j <= s.m.stk@.len(), forall|k: int| 0 <= k < j ==> n_ok((#[trigger] s.m.stk@[k]).n) && inside(*u, x.d, s.m.stk@[k].off, s.m.stk@[k].n as u64),
        decreases s.m.stk@.len() - j,
    {
        let k = &s.m.stk[j];
        if !(k.n == 1 || k.n == 2 || k.n == 4 || k.n == 8) || !inside_x(u, x.d, k.off, k.n as u64) { return false; }
        j += 1;
    }
    true
}

/// The area lent touches no slot of the site.
pub open spec fn area_clear(s: Site, o: u64, k: u64) -> bool { forall|j: int| 0 <= j < s.m.stk@.len() ==> o - k >= (#[trigger] s.m.stk@[j]).off || s.m.stk@[j].off - s.m.stk@[j].n >= o }

pub fn area_clear_x(s: &Site, o: u64, k: u64) -> (r: bool)
    requires k <= o,
    ensures r ==> area_clear(*s, o, k),
{
    let mut j: usize = 0;
    while j < s.m.stk.len()
        invariant j <= s.m.stk@.len(), k <= o, forall|i: int| 0 <= i < j ==> o - k >= (#[trigger] s.m.stk@[i]).off || s.m.stk@[i].off - s.m.stk@[i].n >= o,
        decreases s.m.stk@.len() - j,
    {
        let w = &s.m.stk[j];
        if !(o - k >= w.off || (w.n as u64 <= w.off && w.off - w.n as u64 >= o)) { return false; }
        j += 1;
    }
    true
}

fn kept_sizes_x(u: &Fun, u2: &Fun, s: &Site, x: &Ent) -> (r: bool)
    ensures r ==> kept_sizes(*u, *u2, *s, *x),
{
    let mut j: usize = 0;
    while j < s.kept.len()
        invariant j <= s.kept@.len(), forall|i: int| 0 <= i < j ==> kept_size(*u, *u2, *x, #[trigger] s.kept@[i]),
        decreases s.kept@.len() - j,
    {
        let k = &s.kept[j];
        let n = k.n as u64;
        let z = match u.area { Some(z) => z, None => return false };
        if !(k.n == 1 || k.n == 2 || k.n == 4 || k.n == 8) || u.sees || k.off > z || n > z - k.off { return false; }
        if let (Some(m), Place::Lent(e)) = (u2.area, &x.ar) { if !((*e <= k.off && m <= k.off - *e) || k.off + n <= *e) { return false; } }
        j += 1;
    }
    true
}

pub open spec fn kepts_is(s: Site, s1: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS) -> bool { forall|j: int| 0 <= j < s.kept@.len() ==> kept_is(s.a.ns@, #[trigger] s.kept@[j], s1, ns, fs, m) }

pub fn kepts_x(s: &Site, s1: &Vec<usize>, bs: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, m: &MS) -> (r: bool)
    requires jn_ok(s.a, s1@, a0, *old(a), fs@), entry_ids(a0.ns@, bs@), log_in(a0.ns@, m.log@), forall|i: int| 0 <= i < s.kept@.len() ==> n_ok((#[trigger] s.kept@[i]).n),
    ensures jn_ok(s.a, s1@, a0, *final(a), fs@), r ==> kepts_is(*s, s1@, a0.ns@, fs@, *m),
{
    let mut j: usize = 0;
    while j < s.kept.len()
        invariant
            j <= s.kept@.len(), jn_ok(s.a, s1@, a0, *a, fs@), entry_ids(a0.ns@, bs@), log_in(a0.ns@, m.log@), forall|i: int| 0 <= i < s.kept@.len() ==> n_ok((#[trigger] s.kept@[i]).n),
            forall|i: int| 0 <= i < j ==> kept_is(s.a.ns@, #[trigger] s.kept@[i], s1@, a0.ns@, fs@, *m),
        decreases s.kept@.len() - j,
    {
        if !kept_one(&s.a, &s.kept[j], s1, bs[V_GPR + 7], Ghost(a0), a, fs, m) { return false; }
        j += 1;
    }
    true
}

fn all_past(ps: &Vec<usize>, z: usize) -> (r: bool)
    ensures r ==> forall|i: int| 0 <= i < ps@.len() ==> #[trigger] ps@[i] >= z,
{
    let mut j: usize = 0;
    while j < ps.len()
        invariant j <= ps@.len(), forall|i: int| 0 <= i < j ==> #[trigger] ps@[i] >= z,
        decreases ps@.len() - j,
    {
        if ps[j] < z { return false; }
        j += 1;
    }
    true
}

pub open spec fn mir_sizes(u: Fun, u2: Fun, s: Site, c: Stop, x: Ent, st: SSt) -> bool {
    let n = s.st.frs@.len() as int;
    &&& st.mark.0 == n && n < st.frs@.len() && st.frs@.len() == n + c.st.frs@.len() && !st.frs@[n].out && st.frs@[n].next == s.next && n > 0
    &&& c.st.log@.len() == 0 && c.st.mark.1 == c.st.obs@.len() && c.st.frs@.len() > 0 && c.st.frs@[0].out && c.st.frs@[0].inst == u2.inst && s.st.frs@[0].inst == u.inst
    &&& st.mark.1 < st.obs@.len() && x.ps@.len() == s.st.obs@.len() && x.ps2@.len() == c.st.obs@.len() && picks(x.ps@, st.mark.1 as nat) && picks(x.ps2@, st.obs@.len())
    &&& forall|i: int| 0 <= i < x.ps2@.len() ==> #[trigger] x.ps2@[i] >= st.mark.1
}

pub fn mir_sizes_x(u: &Fun, u2: &Fun, s: &Site, c: &Stop, x: &Ent, st: &SSt) -> (r: bool)
    ensures r ==> mir_sizes(*u, *u2, *s, *c, *x, *st),
{
    let n = s.st.frs.len();
    if st.mark.0 != n || n == 0 || n >= st.frs.len() || st.frs.len() - n != c.st.frs.len() || st.frs[n].out { return false; }
    match (st.frs[n].next, s.next) { (Some(b), Some(d)) => if b != d { return false; }, (None, None) => {}, _ => return false }
    c.st.log.len() == 0 && c.st.mark.1 == c.st.obs.len() && c.st.frs[0].out && c.st.frs[0].inst == u2.inst && s.st.frs[0].inst == u.inst && st.mark.1 < st.obs.len() && x.ps.len() == s.st.obs.len() && x.ps2.len() == c.st.obs.len() && picks_x(&x.ps, st.mark.1)
        && picks_x(&x.ps2, st.obs.len()) && all_past(&x.ps2, st.mark.1)
}

/// What the numbers say of the machine.
pub open spec fn mach_sizes(u: Fun, u2: Fun, s: Site, c: Stop, x: Ent, m: MS) -> bool {
    &&& plain(s.a.ns@) && plain(c.a.ns@) && x.ids@.len() == s.nv && x.ids2@.len() == c.nv
    &&& fun_ok(u) && fun_ok(u2) && c.m.pc == m.pc && c.m.hs@ == u2.hs@ && m.hs@ == u.hs@
    &&& c.m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && c.m.x@.len() == 0 && c.m.log@.len() == 0 && c.m.stk@.len() == 0 && c.m.g@.len() == 16
    &&& m.g@.len() == 16 && s.m.g@.len() == 16
    &&& (if s.m.pc == OUT { x.d == 0 } else { 8 <= x.d }) && c.m.pc != OUT && x.d <= u.g.stk && x.d % 16 == 0 && has_left(u, u2, s.to == s.f, x.d) && forall|j: int| 0 <= j < u.hs@.len() ==> (#[trigger] u.hs@[j]).off + 8 <= x.d
    &&& kept_sizes(u, u2, s, x) && crate::ef_call::bare_sizes(u, u2, s, x) && site_slots(u, s, x) && still_calls(u, u2, s, m) && args_sent(u2, s, x, m) && crate::ef_call::sure(u, c) && crate::ef_call::clear(u, u2, c, x) && (u2.area matches Some(k) ==> area_in(u, x.d, x.ar, k) && (x.ar matches Place::Frame(o) ==> area_clear(s, o, k)))
}

/// `has_left`.
pub fn has_left_x(u: &Fun, u2: &Fun, same: bool, d: u64) -> (r: bool)
    ensures r ==> has_left(*u, *u2, same, d),
{
    if same { return d <= u.rec && 16 <= u.rec; }
    if u2.rec > 0xffff_ffff || u2.need > u.need { return false; }
    let (n, left) = (u2.rec * 126, u.need - u2.need);
    n <= left && d <= left - n && 16 <= left - n
}

/// A slot is argument word `k`.
fn find_slot(stk: &Vec<Slot>, d: u64, k: usize, t: Option<usize>) -> (r: Option<usize>)
    ensures r matches Some(j) ==> arg_slot(stk@, d as int, k as int, j as int) && (t matches Some(t) ==> stk@[j as int].t == t),
{
    if k > 0xffff || d < 8 + 8 * k as u64 { return None; }
    let mut j: usize = 0;
    while j < stk.len()
        invariant j <= stk@.len(), k <= 0xffff, d >= 8 + 8 * k,
        decreases stk@.len() - j,
    {
        if stk[j].off == d - 8 - 8 * k as u64 && stk[j].n == 8 && match t { Some(t) => stk[j].t == t, None => true } { return Some(j); }
        j += 1;
    }
    None
}

pub fn args_sent_x(u2: &Fun, s: &Site, x: &Ent, m: &MS) -> (r: bool)
    ensures r ==> args_sent(*u2, *s, *x, *m),
{
    let n = argc_x(&u2.g.gs);
    if n == usize::MAX || x.args.len() != n || (s.m.pc == OUT && n != 0) { return false; }
    let mut k: usize = 0;
    while k < n
        invariant k <= n, n == x.args@.len(), forall|i: int| 0 <= i < k ==> #[trigger] arg_there(*s, *x, *m, i),
        decreases n - k,
    {
        match (find_slot(&s.m.stk, x.d, k, None), find_slot(&m.stk, x.d, k, Some(x.args[k]))) {
            (Some(i), Some(j)) => { proof { assert(arg_slot(s.m.stk@, x.d as int, k as int, i as int) && arg_slot(m.stk@, x.d as int, k as int, j as int)); assert(arg_there(*s, *x, *m, k as int)); } },
            _ => return false,
        }
        k += 1;
    }
    true
}

/// `clear`.
pub fn clear_x(u: &Fun, u2: &Fun, c: &Stop, x: &Ent) -> (r: bool)
    ensures r ==> crate::ef_call::clear(*u, *u2, *c, *x),
{
    match (u2.area, &x.ar) {
        (Some(k), Place::Frame(o)) => u2.sees || !crate::ef_olds::has_held_x(&c.cans) || inside_x(u, x.d, *o, k),
        _ => true,
    }
}

pub fn mach_sizes_x(u: &Fun, u2: &Fun, s: &Site, c: &Stop, x: &Ent, m: &MS) -> (r: bool)
    requires plain(s.a.ns@), plain(c.a.ns@), fun_ok(*u), fun_ok(*u2),
    ensures r ==> mach_sizes(*u, *u2, *s, *c, *x, *m),
{
    if x.ids.len() != s.nv || x.ids2.len() != c.nv || c.m.pc != m.pc || !holes_same_x(&c.m.hs, &u2.hs) || !holes_same_x(&m.hs, &u.hs) || !is_free(&c.m.fl) || c.m.x.len() != 0 || c.m.log.len() != 0 || c.m.stk.len() != 0 { return false; }
    if c.m.g.len() != 16 || m.g.len() != 16 || s.m.g.len() != 16 || m.pc == OUT || (if s.m.pc == OUT { x.d != 0 } else { x.d < 8 }) || x.d > u.g.stk || x.d % 16 != 0 || !has_left_x(u, u2, s.to == s.f, x.d) || !under(u, x.d) || !site_slots_x(u, s, x) || !kept_sizes_x(u, u2, s, x) || !crate::ef_bared::bare_sizes_x(u, u2, s, x) { return false; }
    if (u.still && m.log.len() > 0) || (!u2.still && (u.still || crate::ef_olds::has_old_x(&s.cans))) || (!u2.keeps && (u.keeps || crate::ef_olds::has_held_x(&s.cans))) { return false; }
    if !args_sent_x(u2, s, x, m) || (!u.sees && u.area.is_some() && !crate::ef_olds::olds_held_x(&c.cans)) || !clear_x(u, u2, c, x) { return false; }
    match u2.area {
        Some(k) => area_in_x(u, x.d, &x.ar, k) && match x.ar { Place::Frame(o) => area_clear_x(s, o, k), _ => true },
        None => true,
    }
}

// ---- terms ----


pub open spec fn frs_is(cs: Seq<Node>, c: Seq<SFr>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: Seq<SFr>, lo: int, ps: Seq<usize>) -> bool { forall|i: int| 0 <= i < c.len() ==> fr_is(cs, #[trigger] c[i], ids, ns, fs, k[lo + i], ps) }

/// The activations `frs`, `lo` and up, are `c`.
fn frs_join(cs: &Arena, c: &Vec<SFr>, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, st: &SSt, lo: usize, ps: &Vec<usize>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), st_in(a0.ns@, *st), lo + c@.len() <= st.frs@.len(),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> frs_is(cs.ns@, c@, ids@, a0.ns@, fs@, st.frs@, lo as int, ps@),
{
    let mut j: usize = 0;
    while j < c.len()
        invariant
            j <= c@.len(), lo + c@.len() <= st.frs@.len(), jn_ok(*cs, ids@, a0, *a, fs@), st_in(a0.ns@, *st),
            forall|i: int| 0 <= i < j ==> fr_is(cs.ns@, #[trigger] c@[i], ids@, a0.ns@, fs@, st.frs@[lo + i], ps@),
        decreases c@.len() - j,
    {
        let z = st.frs.len();
        if !fr_join(cs, &c[j], ids, Ghost(a0), a, fs, &st.frs[lo + j], ps) { return false; }
        j += 1;
    }
    true
}

pub open spec fn obs_is(cs: Seq<Node>, c: Seq<Ob>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: Seq<Ob>, ps: Seq<usize>) -> bool { forall|i: int| 0 <= i < c.len() ==> ob_is_at(cs, #[trigger] c[i], ids, ns, fs, k[ps[i] as int], ps) }

fn obs_join(cs: &Arena, c: &Vec<Ob>, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, st: &SSt, ps: &Vec<usize>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), st_in(a0.ns@, *st), ps@.len() == c@.len(), forall|i: int| 0 <= i < ps@.len() ==> #[trigger] ps@[i] < st.obs@.len(),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> obs_is(cs.ns@, c@, ids@, a0.ns@, fs@, st.obs@, ps@),
{
    let mut j: usize = 0;
    while j < c.len()
        invariant
            j <= c@.len(), ps@.len() == c@.len(), jn_ok(*cs, ids@, a0, *a, fs@), st_in(a0.ns@, *st), forall|i: int| 0 <= i < ps@.len() ==> #[trigger] ps@[i] < st.obs@.len(),
            forall|i: int| 0 <= i < j ==> ob_is_at(cs.ns@, #[trigger] c@[i], ids@, a0.ns@, fs@, st.obs@[ps@[i] as int], ps@),
        decreases c@.len() - j,
    {
        if !ob_join(cs, &c[j], ids, Ghost(a0), a, fs, &st.obs[ps[j]], ps) { return false; }
        j += 1;
    }
    true
}

pub open spec fn regs_is(cs: Seq<Node>, c: MS, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS, all: bool) -> bool { forall|r: int| 0 <= r < 16 && (all || saved(r)) ==> term_is(cs, #[trigger] c.g@[r], ids, ns, fs, m.g@[r]) }

pub fn saved_x(r: usize) -> (b: bool)
    ensures b == saved(r as int),
{
    r == 3 || r == 5 || (12 <= r && r < 16)
}

/// The registers are the same: all, or those that a callee preserves.
fn regs_join(cs: &Arena, c: &MS, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, m: &MS, all: bool) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), c.g@.len() == 16, m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a0.ns@.len(),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> regs_is(cs.ns@, *c, ids@, a0.ns@, fs@, *m, all),
{
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, jn_ok(*cs, ids@, a0, *a, fs@), c.g@.len() == 16, m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a0.ns@.len(),
            forall|i: int| 0 <= i < k && (all || saved(i)) ==> term_is(cs.ns@, #[trigger] c.g@[i], ids@, a0.ns@, fs@, m.g@[i]),
        decreases 16 - k,
    {
        if (all || saved_x(k)) && !term_same(cs, c.g[k], ids, Ghost(a0), a, fs, m.g[k]) { return false; }
        k += 1;
    }
    true
}

pub open spec fn slots_is(cs: Seq<Node>, c: MS, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS) -> bool { forall|k: int| 0 <= k < c.stk@.len() ==> #[trigger] slot_is(cs, c.stk@[k], ids, ns, fs, m) }

pub open spec fn slot_is(cs: Seq<Node>, k: Slot, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS) -> bool { exists|j: int| #[trigger] slot_as(cs, ids, ns, fs, k, m.stk@, j) }

fn slots_join(cs: &Arena, c: &MS, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, Ghost(stk): Ghost<u64>, m: &MS) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), ms_in(a0.ns@, stk, *m),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> slots_is(cs.ns@, *c, ids@, a0.ns@, fs@, *m),
{
    let mut k: usize = 0;
    proof { assert forall|j: int| 0 <= j < m.stk@.len() implies (#[trigger] m.stk@[j]).t < a0.ns@.len() by { assert(slot_in(a0.ns@, stk, m.stk@[j])); } }
    while k < c.stk.len()
        invariant
            k <= c.stk@.len(), jn_ok(*cs, ids@, a0, *a, fs@), forall|j: int| 0 <= j < m.stk@.len() ==> (#[trigger] m.stk@[j]).t < a0.ns@.len(),
            forall|i: int| 0 <= i < k ==> #[trigger] slot_is(cs.ns@, c.stk@[i], ids@, a0.ns@, fs@, *m),
        decreases c.stk@.len() - k,
    {
        match slot_same_x(cs, ids, Ghost(a0), a, fs, &c.stk[k], &m.stk) { Some(j) => { proof { assert(slot_as(cs.ns@, ids@, a0.ns@, fs@, c.stk@[k as int], m.stk@, j as int)); } }, None => return false }
        k += 1;
    }
    true
}

// ---- the callee's variables ----

/// `r` is the return address, `pc` bytes from the base, and in its slot; after a tail jump it is the caller's.
pub open spec fn ret_slot(ns: Seq<Node>, bs: Seq<usize>, m: MS, r: usize, d: u64, pc: u64) -> bool {
    r < ns.len() && if pc == OUT { r == bs[V_RET as int] } else {
        (exists|j: int| 0 <= j < m.stk@.len() && (#[trigger] m.stk@[j]).off == d && m.stk@[j].n == 8 && m.stk@[j].t == r) && forall|q: Rho| #[trigger] val(ns, q, r) == wrap(val(ns, q, bs[V_BASE as int]) + pc)
    }
}

fn find_ret(a: &Arena, bs: &Vec<usize>, Ghost(stk): Ghost<u64>, m: &MS, d: u64, pc: u64) -> (r: Option<usize>)
    requires a.wf(), entry_ids(a.ns@, bs@), ms_in(a.ns@, stk, *m),
    ensures r matches Some(e) ==> ret_slot(a.ns@, bs@, *m, e, d, pc),
{
    proof { assert(bs@[V_BASE as int] < a.ns@.len() && bs@[V_RET as int] < a.ns@.len()); }
    if pc == OUT { return Some(bs[V_RET]); }
    let mut j: usize = 0;
    while j < m.stk.len()
        invariant a.wf(), entry_ids(a.ns@, bs@), ms_in(a.ns@, stk, *m), pc != OUT,
        decreases m.stk@.len() - j,
    {
        proof { assert(slot_in(a.ns@, stk, m.stk@[j as int])); assert(bs@[V_BASE as int] < a.ns@.len()); }
        if m.stk[j].off == d && m.stk[j].n == 8 { return match x_off(a, m.stk[j].t, bs[V_BASE]) { Some(c) => if c == pc { Some(m.stk[j].t) } else { None }, None => None }; }
        j += 1;
    }
    None
}

/// The terms of the callee's entry.
pub open spec fn entry_of(bs: Seq<usize>, m: MS, ret: usize, args: Seq<usize>) -> Seq<usize> {
    seq![bs[V_BASE as int], bs[V_FS as int], ret, m.g@[4]] + m.g@ + Seq::new((V_CUT - V_ARG) as nat, |k: int| if k < args.len() { args[k] } else { bs[V_BASE as int] })
}

fn entry_x(bs: &Vec<usize>, m: &MS, ret: usize, args: &Vec<usize>) -> (r: Vec<usize>)
    requires bs@.len() == V_CUT, m.g@.len() == 16,
    ensures r@ == entry_of(bs@, *m, ret, args@),
{
    let mut r: Vec<usize> = Vec::new();
    r.push(bs[V_BASE]);
    r.push(bs[V_FS]);
    r.push(ret);
    r.push(m.g[4]);
    let mut k: usize = 0;
    while k < 16
        invariant k <= 16, m.g@.len() == 16, bs@.len() == V_CUT, r@ == seq![bs@[V_BASE as int], bs@[V_FS as int], ret, m.g@[4]] + m.g@.take(k as int),
        decreases 16 - k,
    {
        r.push(m.g[k]);
        proof { assert(m.g@.take(k + 1) =~= m.g@.take(k as int).push(m.g@[k as int])); }
        k += 1;
    }
    proof { assert(m.g@.take(16) =~= m.g@); }
    let ghost all = entry_of(bs@, *m, ret, args@);
    let mut k: usize = 0;
    proof { assert(r@ =~= all.take(V_ARG as int)); }
    while k < V_CUT - V_ARG
        invariant k <= V_CUT - V_ARG, bs@.len() == V_CUT, m.g@.len() == 16, all == entry_of(bs@, *m, ret, args@), r@ == all.take(V_ARG + k),
        decreases V_CUT - V_ARG - k,
    {
        r.push(if k < args.len() { args[k] } else { bs[V_BASE] });
        proof { assert(all.take(V_ARG + k + 1) =~= all.take(V_ARG + k).push(all[V_ARG + k])); }
        k += 1;
    }
    proof { assert(all.take(V_CUT as int) =~= all); }
    r
}

proof fn lemma_entry(ns: Seq<Node>, q: Rho, bs: Seq<usize>, m: MS, r: usize, args: Seq<usize>, d: u64, pc: u64, ids2: Seq<usize>)
    requires entry_ids(ns, bs), q.vars.len() >= V_CUT, m.g@.len() == 16, ret_slot(ns, bs, m, r, d, pc),
    ensures sq(ns, q, entry_of(bs, m, r, args) + ids2) == q_of(entry_vars(ns, q, m, ret_val(q, pc), args, ids2)), val(ns, q, r) == ret_val(q, pc),
{
    let e = entry_of(bs, m, r, args);
    assert(e.len() == V_CUT);
    assert(val(ns, q, bs[V_BASE as int]) == q.vars[V_BASE as int] && val(ns, q, bs[V_FS as int]) == q.vars[V_FS as int] && val(ns, q, bs[V_RET as int]) == q.vars[V_RET as int]);
    assert(valn(ns, q, e + ids2) =~= entry_vars(ns, q, m, ret_val(q, pc), args, ids2)) by {
        assert forall|i: int| 0 <= i < V_CUT implies valn(ns, q, e + ids2)[i] == entry_vars(ns, q, m, ret_val(q, pc), args, ids2)[i] by { assert((e + ids2)[i] == e[i]); if V_GPR <= i < V_ARG { assert(e[i] == m.g@[i - V_GPR]); } }
        assert forall|i: int| V_CUT <= i < V_CUT + ids2.len() implies valn(ns, q, e + ids2)[i] == entry_vars(ns, q, m, ret_val(q, pc), args, ids2)[i] by { assert((e + ids2)[i] == ids2[i - V_CUT]); }
    }
}

// ---- the check ----

/// `rsp` is `d` bytes below the return address; the area lent is where `ar` says.
pub open spec fn places(ns: Seq<Node>, bs: Seq<usize>, m: MS, d: u64, ar: Place, lent: bool) -> bool {
    &&& forall|q: Rho| #[trigger] val(ns, q, bs[V_RSP as int]) == wrap(val(ns, q, m.g@[4]) + d)
    &&& lent ==> match ar {
        Place::Frame(o) => forall|q: Rho| #[trigger] val(ns, q, bs[V_RSP as int]) == wrap(val(ns, q, m.g@[7]) + o),
        Place::Lent(e) => forall|q: Rho| #[trigger] val(ns, q, m.g@[7]) == wrap(val(ns, q, bs[V_GPR + 7]) + e),
    }
}

pub fn places_x(a: &Arena, bs: &Vec<usize>, m: &MS, d: u64, ar: &Place, lent: bool) -> (r: bool)
    requires a.wf(), entry_ids(a.ns@, bs@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(),
    ensures r ==> places(a.ns@, bs@, *m, d, *ar, lent),
{
    proof { assert(bs@[V_RSP as int] < a.ns@.len() && bs@[V_GPR + 7] < a.ns@.len()); }
    match x_off(a, bs[V_RSP], m.g[4]) { Some(c) => if c != d { return false; }, None => return false }
    if !lent { return true; }
    match ar {
        Place::Frame(o) => match x_off(a, bs[V_RSP], m.g[7]) { Some(c) => c == *o, None => false },
        Place::Lent(e) => match x_off(a, m.g[7], bs[V_GPR + 7]) { Some(c) => c == *e, None => false },
    }
}

/// Everything about the caller's half, over its terms `s1`.
pub open spec fn caller_is(s: Site, x: Ent, s1: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, lent: bool) -> bool {
    let sa = s.a.ns@;
    &&& term_off(sa, s.m.g@[4], s1, ns, m.g@[4], 8) && regs_is(sa, s.m, s1, ns, fs, m, false) && slots_is(sa, s.m, s1, ns, fs, m) && (lent ==> term_is(sa, s.area, s1, ns, fs, m.g@[7]))
    &&& frs_is(sa, s.st.frs@, s1, ns, fs, st.frs@, 0, x.ps@) && obs_is(sa, s.st.obs@, s1, ns, fs, st.obs@, x.ps@)
    &&& match (s.dest, st.frs@[s.st.frs@.len() as int].dest) { (Some(e), Some(d)) => pl_is(sa, e, s1, ns, fs, d, x.ps@), (None, None) => true, _ => false }
    &&& forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> facts_ok(sa, sq(ns, q, s1), s.facts@)
}

fn caller_x(s: &Site, x: &Ent, s1: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, Ghost(stk): Ghost<u64>, m: &MS, st: &SSt, lent: bool) -> (r: bool)
    requires
        jn_ok(s.a, s1@, a0, *old(a), fs@), ms_in(a0.ns@, stk, *m), st_in(a0.ns@, *st), m.g@.len() == 16, s.m.g@.len() == 16, s.st.frs@.len() < st.frs@.len(), x.ps@.len() == s.st.obs@.len(),
        forall|i: int| 0 <= i < x.ps@.len() ==> #[trigger] x.ps@[i] < st.obs@.len(),
    ensures jn_ok(s.a, s1@, a0, *final(a), fs@), r ==> caller_is(*s, *x, s1@, a0.ns@, fs@, *m, *st, lent),
{
    let n = s.st.frs.len();
    if !term_off_x(&s.a, s.m.g[4], s1, Ghost(a0), a, Ghost(fs@), m.g[4], 8) || !regs_join(&s.a, &s.m, s1, Ghost(a0), a, fs, m, false) || !slots_join(&s.a, &s.m, s1, Ghost(a0), a, fs, Ghost(stk), m) { return false; }
    if lent && !term_same(&s.a, s.area, s1, Ghost(a0), a, fs, m.g[7]) { return false; }
    if !frs_join(&s.a, &s.st.frs, s1, Ghost(a0), a, fs, st, 0, &x.ps) || !obs_join(&s.a, &s.st.obs, s1, Ghost(a0), a, fs, st, &x.ps) { return false; }
    proof { assert(fr_in(a0.ns@, st.frs@[n as int])); }
    match (&s.dest, &st.frs[n].dest) { (Some(e), Some(d)) => if !pl_join(&s.a, e, s1, Ghost(a0), a, fs, d, &x.ps) { return false; }, (None, None) => {}, _ => return false }
    facts_join(&s.a, &s.facts, s1, Ghost(a0), a, fs)
}

/// The callee's half, over `s2`.
pub open spec fn callee_is(c: Stop, n: int, x: Ent, s2: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt) -> bool {
    let ca = c.a.ns@;
    &&& regs_is(ca, c.m, s2, ns, fs, m, true) && frs_is(ca, c.st.frs@, s2, ns, fs, st.frs@, n, x.ps2@) && obs_is(ca, c.st.obs@, s2, ns, fs, st.obs@, x.ps2@)
    &&& forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> facts_ok(ca, sq(ns, q, s2), c.facts@)
}

fn callee_x(c: &Stop, n: usize, x: &Ent, s2: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, Ghost(stk): Ghost<u64>, m: &MS, st: &SSt) -> (r: bool)
    requires
        jn_ok(c.a, s2@, a0, *old(a), fs@), ms_in(a0.ns@, stk, *m), st_in(a0.ns@, *st), m.g@.len() == 16, c.m.g@.len() == 16, n + c.st.frs@.len() == st.frs@.len(), x.ps2@.len() == c.st.obs@.len(),
        forall|i: int| 0 <= i < x.ps2@.len() ==> #[trigger] x.ps2@[i] < st.obs@.len(),
    ensures jn_ok(c.a, s2@, a0, *final(a), fs@), r ==> callee_is(*c, n as int, *x, s2@, a0.ns@, fs@, *m, *st),
{
    regs_join(&c.a, &c.m, s2, Ghost(a0), a, fs, m, true) && frs_join(&c.a, &c.st.frs, s2, Ghost(a0), a, fs, st, n, &x.ps2) && obs_join(&c.a, &c.st.obs, s2, Ghost(a0), a, fs, st, &x.ps2)
        && facts_join(&c.a, &c.facts, s2, Ghost(a0), a, fs)
}

/// `lends_by`.
pub fn lends_x(a: &Arena, fs: &Vec<Fact>, u: &Fun, u2: &Fun, x: &Ent, st: &SSt) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures r ==> lends_by(a.ns@, fs@, *u, *u2, *x, *st),
{
    match (u2.area, &x.ar) {
        (Some(k), Place::Frame(o)) => inside_x(u, x.d, *o, k) || (k <= *o && k as usize as u64 == k && crate::ef_see::alone(a, fs, &crate::ef_sight::Sp { o: 0, n: k as usize, pos: *o, x: 0, fs: Ghost(fs@) }, u.g.stk, st)),
        _ => true,
    }
}

/// **The node, in the code of `u`, is at the entry `c` of `u2`, called at the site `s`.**
pub fn calls_x(Ghost(t): Ghost<Tab>, u: &Fun, u2: &Fun, s: &Site, c: &Stop, x: &Ent, bs: &Vec<usize>, a: &mut Arena, fs: &Vec<Fact>, Ghost(stk): Ghost<u64>, m: &MS, st: &SSt) -> (r: bool)
    requires
        x.t < t.sites.len(), t.sites[x.t as int] == *s, s.f < t.funs.len(), t.funs[s.f as int] == *u, s.to < t.funs.len(), t.funs[s.to as int] == *u2, fun_ok(*u), fun_ok(*u2),
        old(a).wf(), plain(c.a.ns@), plain(s.a.ns@), entry_ids(old(a).ns@, bs@), ids_in(old(a).ns@, x.ids@), ids_in(old(a).ns@, x.ids2@), facts_in(old(a).ns@, fs@), ms_in(old(a).ns@, stk, *m),
        st_in(old(a).ns@, *st), log_in(old(a).ns@, m.log@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> calls(t, *c, *x, old(a).ns@, fs@, *m, *st),
{
    let ghost a0 = *a;
    if c.f != s.to || !mach_sizes_x(u, u2, s, c, x, m) || !mir_sizes_x(u, u2, s, c, x, st) { return false; }
    let lent = u2.area.is_some();
    if !places_x(a, bs, m, x.d, &x.ar, lent) || !lends_x(a, fs, u, u2, x, st) || !crate::ef_bared::bares_off_x(s, u, a, fs, st) { return false; }
    let e = match find_ret(a, bs, Ghost(stk), m, x.d, s.m.pc) { Some(e) => e, None => return false };
    proof { assert(ids_in(a0.ns@, bs@)); }
    let es = entry_x(bs, m, e, &x.args);
    proof {
        assert forall|i: int| 0 <= i < es@.len() implies (#[trigger] es@[i]) < a0.ns@.len() by {
            if V_GPR <= i < V_ARG { assert(es@[i] == m.g@[i - V_GPR]); }
            if i >= V_ARG && i - V_ARG < x.args@.len() {
                assert(arg_there(*s, *x, *m, i - V_ARG));
                let j = choose|j: int| #[trigger] arg_slot(m.stk@, x.d as int, i - V_ARG, j) && m.stk@[j].t == x.args@[i - V_ARG];
                assert(slot_in(a0.ns@, stk, m.stk@[j]));
            }
        }
    }
    let s1 = both(bs, &x.ids, Ghost(a0.ns@));
    let s2 = both(&es, &x.ids2, Ghost(a0.ns@));
    if !caller_x(s, x, &s1, Ghost(a0), a, fs, Ghost(stk), m, st, lent) { return false; }
    proof { assert forall|i: int| 0 <= i < s.kept@.len() implies n_ok((#[trigger] s.kept@[i]).n) by { assert(kept_size(*u, *u2, *x, s.kept@[i])); } }
    if !kepts_x(s, &s1, bs, Ghost(a0), a, fs, m) { return false; }
    proof { assert forall|i: int| 0 <= i < s.bare@.len() implies n_ok((#[trigger] s.bare@[i]).n) by { assert(crate::ef_call::bare_size(*u, *u2, *x, s.bare@[i])); } }
    if !crate::ef_bared::bares_x(s, &s1, bs[V_RSP], Ghost(a0), a, fs, m) { return false; }
    if !callee_x(c, s.st.frs.len(), x, &s2, Ghost(a0), a, fs, Ghost(stk), m, st) { return false; }
    if !crate::ef_cans::rds_join(&s.a, &s.cans, &s1, Ghost(a0), a, fs, &m.log) || !crate::ef_cans::rds_join(&c.a, &c.cans, &s2, Ghost(a0), a, fs, &m.log) { return false; }
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), m.log@); lemma_lmem_ext(a0, a1, rho0(), st.log@); }
    let r = logs_same(a, fs, &m.log, &st.log, but_x(u));
    proof {
        lemma_ext_trans(a0, a1, *a);
        if r { lemma_calls(t, *c, *x, a0, a1, bs@, e, fs@, *m, *st); }
    }
    r
}

/// What the parts of the check give.
pub open spec fn checked(t: Tab, c: Stop, x: Ent, a0: Arena, a1: Arena, bs: Seq<usize>, e: usize, fs: Seq<Fact>, m: MS, st: SSt) -> bool {
    let s = t.sites[x.t as int];
    let (u, u2, ns, n) = (t.funs[s.f as int], t.funs[s.to as int], a0.ns@, s.st.frs@.len() as int);
    &&& mach_sizes(u, u2, s, c, x, m) && mir_sizes(u, u2, s, c, x, st) && places(ns, bs, m, x.d, x.ar, u2.area is Some) && lends_by(ns, fs, u, u2, x, st) && ret_slot(ns, bs, m, e, x.d, s.m.pc)
    &&& kepts_is(s, bs + x.ids@, ns, fs, m) && crate::ef_bared::bares_is(s, bs + x.ids@, ns, fs, m) && crate::ef_call::bares_off(ns, fs, s, u, st) && caller_is(s, x, bs + x.ids@, ns, fs, m, st, u2.area is Some) && callee_is(c, n, x, entry_of(bs, m, e, x.args@) + x.ids2@, ns, fs, m, st)
    &&& entry_ids(ns, bs) && ext(a0, a1) && facts_in(ns, fs) && log_in(ns, m.log@) && log_in(ns, st.log@)
    &&& forall|q: Rho| lit(q, but(u)) && #[trigger] facts_ok(a1.ns@, q, fs) ==> logs(a1.ns@, q, m.log@, st.log@, but(u))
    &&& rds_are(s.a.ns@, s.cans@, bs + x.ids@, ns, fs, m.log@) && rds_are(c.a.ns@, c.cans@, entry_of(bs, m, e, x.args@) + x.ids2@, ns, fs, m.log@)
}

proof fn lemma_calls(t: Tab, c: Stop, x: Ent, a0: Arena, a1: Arena, bs: Seq<usize>, e: usize, fs: Seq<Fact>, m: MS, st: SSt)
    requires checked(t, c, x, a0, a1, bs, e, fs, m, st), x.t < t.sites.len(), t.sites[x.t as int].f < t.funs.len(), t.sites[x.t as int].to < t.funs.len(), c.f == t.sites[x.t as int].to,
    ensures calls(t, c, x, a0.ns@, fs, m, st),
{
    let s = t.sites[x.t as int];
    let (u, u2) = (t.funs[s.f as int], t.funs[s.to as int]);
    assert(sizes(t, c, x, m, st));
    assert forall|q: Rho| sane(u, q) && #[trigger] facts_ok(a0.ns@, q, fs) implies parts(t, c, x, a0.ns@, q, m, st) by {
        lemma_vars_at(a0.ns@, q, bs, x.ids@);
        lemma_entry(a0.ns@, q, bs, m, e, x.args@, x.d, s.m.pc, x.ids2@);
        lemma_lit(u, q);
        assert(lit(q, None));
        assert(logs(a0.ns@, q, m.log@, st.log@, but(u))) by {
            crate::tv_cut::lemma_facts_ext(a0, a1, fs);
            assert(facts_ok(a1.ns@, q, fs));
            lemma_lmem_ext(a0, a1, q, m.log@);
            lemma_lmem_ext(a0, a1, q, st.log@);
        }
        lemma_caller(t, c, x, a0.ns@, q, bs, fs, m, st);
        assert forall|k: int| 0 <= k < s.kept@.len() implies kept_same(s.a.ns@, vars_at(a0.ns@, q, x.ids@), #[trigger] s.kept@[k], a0.ns@, q, m.log@) by {
            assert(kept_is(s.a.ns@, s.kept@[k], bs + x.ids@, a0.ns@, fs, m));
            reveal(kept_is);
        }
        crate::ef_bared::lemma_bares_are(s, u, bs + x.ids@, x.ids@, a0.ns@, q, fs, m, st);
        lemma_callee(t, c, x, a0.ns@, q, entry_of(bs, m, e, x.args@) + x.ids2@, fs, m, st);
        lemma_places(a0.ns@, q, bs, m, x.d, x.ar, u2.area is Some);
        assert(lends(a0.ns@, q, u, u2, x, st)) by { reveal(lends); }
    }
    reveal(calls);
}

proof fn lemma_minus(x: u64, y: u64, d: u64)
    requires x == wrap(y + d),
    ensures y == wrap(x - d),
{
}

proof fn lemma_places(ns: Seq<Node>, q: Rho, bs: Seq<usize>, m: MS, d: u64, ar: Place, lent: bool)
    requires places(ns, bs, m, d, ar, lent), entry_ids(ns, bs), q.vars.len() >= V_CUT,
    ensures val(ns, q, m.g@[4]) == wrap(q.vars[V_RSP as int] - d), lent ==> area_at(ar, q, val(ns, q, m.g@[7])),
{
    assert(val(ns, q, bs[V_RSP as int]) == q.vars[V_RSP as int] && val(ns, q, bs[V_GPR + 7]) == q.vars[V_GPR + 7]);
    lemma_minus(q.vars[V_RSP as int], val(ns, q, m.g@[4]), d);
    if let Place::Frame(o) = ar { if lent { lemma_minus(q.vars[V_RSP as int], val(ns, q, m.g@[7]), o); } }
}

proof fn lemma_caller(t: Tab, c: Stop, x: Ent, ns: Seq<Node>, q: Rho, bs: Seq<usize>, fs: Seq<Fact>, m: MS, st: SSt)
    requires caller_is(t.sites[x.t as int], x, bs + x.ids@, ns, fs, m, st, t.funs[t.sites[x.t as int].to as int].area is Some), facts_ok(ns, q, fs),
    ensures ({
        let s = t.sites[x.t as int];
        let (sa, r1, n) = (s.a.ns@, sq(ns, q, bs + x.ids@), s.st.frs@.len() as int);
        &&& facts_ok(sa, r1, s.facts@) && val(sa, r1, s.m.g@[4]) == wrap(val(ns, q, m.g@[4]) + 8)
        &&& forall|r: int| 0 <= r < 16 && saved(r) ==> val(sa, r1, #[trigger] s.m.g@[r]) == val(ns, q, m.g@[r])
        &&& forall|k: int| 0 <= k < s.m.stk@.len() ==> #[trigger] slot_same(sa, r1, s.m.stk@[k], ns, q, m.stk@)
        &&& t.funs[s.to as int].area is Some ==> val(sa, r1, s.area) == val(ns, q, m.g@[7])
        &&& forall|i: int| 0 <= i < n ==> fr_same(sa, r1, #[trigger] s.st.frs@[i], ns, q, st.frs@[i], x.ps@)
        &&& forall|i: int| 0 <= i < s.st.obs@.len() ==> ob_same(sa, r1, #[trigger] s.st.obs@[i], ns, q, st.obs@[x.ps@[i] as int], x.ps@)
        &&& to_same(sa, r1, s.dest, ns, q, st.frs@[n].dest, x.ps@)
    }),
{
    let s = t.sites[x.t as int];
    let (sa, s1) = (s.a.ns@, bs + x.ids@);
    let r1 = sq(ns, q, s1);
    assert forall|r: int| 0 <= r < 16 && saved(r) implies val(sa, r1, #[trigger] s.m.g@[r]) == val(ns, q, m.g@[r]) by { assert(term_is(sa, s.m.g@[r], s1, ns, fs, m.g@[r])); }
    assert forall|k: int| 0 <= k < s.m.stk@.len() implies #[trigger] slot_same(sa, r1, s.m.stk@[k], ns, q, m.stk@) by {
        assert(slot_is(sa, s.m.stk@[k], s1, ns, fs, m));
        let j = choose|j: int| #[trigger] slot_as(sa, s1, ns, fs, s.m.stk@[k], m.stk@, j);
        assert(m.stk@[j].off == s.m.stk@[k].off);
    }
    assert forall|i: int| 0 <= i < s.st.frs@.len() implies fr_same(sa, r1, #[trigger] s.st.frs@[i], ns, q, st.frs@[i], x.ps@) by { reveal(fr_is); assert(fr_is(sa, s.st.frs@[i], s1, ns, fs, st.frs@[0 + i], x.ps@)); }
    assert forall|i: int| 0 <= i < s.st.obs@.len() implies ob_same(sa, r1, #[trigger] s.st.obs@[i], ns, q, st.obs@[x.ps@[i] as int], x.ps@) by { reveal(ob_is_at); assert(ob_is_at(sa, s.st.obs@[i], s1, ns, fs, st.obs@[x.ps@[i] as int], x.ps@)); }
}

proof fn lemma_callee(t: Tab, c: Stop, x: Ent, ns: Seq<Node>, q: Rho, s2: Seq<usize>, fs: Seq<Fact>, m: MS, st: SSt)
    requires callee_is(c, t.sites[x.t as int].st.frs@.len() as int, x, s2, ns, fs, m, st), facts_ok(ns, q, fs),
    ensures ({
        let (ca, r2, n) = (c.a.ns@, sq(ns, q, s2), t.sites[x.t as int].st.frs@.len() as int);
        &&& facts_ok(ca, r2, c.facts@)
        &&& forall|r: int| 0 <= r < 16 ==> val(ca, r2, #[trigger] c.m.g@[r]) == val(ns, q, m.g@[r])
        &&& forall|i: int| 0 <= i < c.st.frs@.len() ==> fr_same(ca, r2, #[trigger] c.st.frs@[i], ns, q, st.frs@[n + i], x.ps2@)
        &&& forall|i: int| 0 <= i < c.st.obs@.len() ==> ob_same(ca, r2, #[trigger] c.st.obs@[i], ns, q, st.obs@[x.ps2@[i] as int], x.ps2@)
    }),
{
    let (ca, r2, n) = (c.a.ns@, sq(ns, q, s2), t.sites[x.t as int].st.frs@.len() as int);
    assert forall|r: int| 0 <= r < 16 implies val(ca, r2, #[trigger] c.m.g@[r]) == val(ns, q, m.g@[r]) by { assert(term_is(ca, c.m.g@[r], s2, ns, fs, m.g@[r])); }
    assert forall|i: int| 0 <= i < c.st.frs@.len() implies fr_same(ca, r2, #[trigger] c.st.frs@[i], ns, q, st.frs@[n + i], x.ps2@) by { reveal(fr_is); assert(fr_is(ca, c.st.frs@[i], s2, ns, fs, st.frs@[n + i], x.ps2@)); }
    assert forall|i: int| 0 <= i < c.st.obs@.len() implies ob_same(ca, r2, #[trigger] c.st.obs@[i], ns, q, st.obs@[x.ps2@[i] as int], x.ps2@) by { reveal(ob_is_at); assert(ob_is_at(ca, c.st.obs@[i], s2, ns, fs, st.obs@[x.ps2@[i] as int], x.ps2@)); }
}

} // verus!
