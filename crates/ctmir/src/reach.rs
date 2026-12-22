//! The shipped program's MIR reachability (CT-ASM C4b): which instances of the shipped build's dumps code can run.
//! A walk (`xwalk`) starts at an instance called from outside MIR (the entry fn or an extern indicator,
//! `MonoRow::entry`) or one a static's initializer points at (`start`), and steps along E9's collector edges
//! (`e9::edge`) inside one dump or to the same fn in any dump (`same_fn`: the same name or the same symbol; a call into
//! another crate lands on its defining dump's copy). `reach_pipeline`'s line `reach <path> unreached` claims that no
//! instance whose key or name is `<path>` is on a walk (`no_reach`): ct-check takes a CT-ASM root as `absent` only
//! with that line, so an absent root is one no code can run, never one whose symbol the matching missed.
#[allow(unused_imports)]
use crate::e9::*;
use crate::e9_check::{x_mono_row, x_succs};
#[allow(unused_imports)]
use crate::e9_rec::*;
use crate::json::{bytes_eq, parse};
#[allow(unused_imports)]
use crate::json::*;
use crate::look::x_inst_idx;
#[allow(unused_imports)]
use crate::mir::*;
use crate::pipeline::cat;
#[cfg(verus_keep_ghost)]
use crate::rel::views;
use crate::schema::decode_parts;
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
#[cfg(verus_keep_ghost)]
use crate::sem::inst_idx;
#[cfg(verus_keep_ghost)]
use crate::text::no_nl;
use crate::text::{has_nl, put};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the statement

/// Instance `a.1` of dump `a.0` exists.
pub open spec fn node(ds: Seq<Dump9>, a: (nat, nat)) -> bool { a.0 < ds.len() && a.1 < ds[a.0 as int].m.insts@.len() }

pub open spec fn inst_of(ds: Seq<Dump9>, a: (nat, nat)) -> Inst { ds[a.0 as int].m.insts@[a.1 as int] }

/// `a` and `b` are one fn: the same name, or the same symbol.
pub open spec fn same_fn(ds: Seq<Dump9>, a: (nat, nat), b: (nat, nat)) -> bool {
    inst_of(ds, a).name@ == inst_of(ds, b).name@
        || (inst_of(ds, a).mangled is Some && inst_of(ds, b).mangled is Some
            && inst_of(ds, a).mangled->Some_0@ == inst_of(ds, b).mangled->Some_0@)
}

/// Code outside MIR runs `a`: the entry fn or an extern indicator, or a fn a static's initializer points at.
pub open spec fn start(ds: Seq<Dump9>, a: (nat, nat)) -> bool {
    let (m, e) = (ds[a.0 as int].m, ds[a.0 as int].e);
    (match mono_row(e, m.insts@[a.1 as int].id) { Some(r) => r.entry, None => false })
        || exists|s: int| 0 <= s < e.statics@.len() && #[trigger] in_ids(m, e.statics@[s].raw@, a.1)
}

/// `a` is a fn of `cs`: walks stop there.
pub open spec fn stops(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, a: (nat, nat)) -> bool { exists|c: int| 0 <= c < cs.len() && named(ds, a, #[trigger] cs[c]) }

/// `a` may run `b`: a collector edge inside `a`'s dump, or `b` is the same fn; and `a` is not one of `cs`.
pub open spec fn step(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, a: (nat, nat), b: (nat, nat)) -> bool {
    ((a.0 == b.0 && edge(ds, a.0, a.1, b.1)) || same_fn(ds, a, b)) && !stops(ds, cs, a)
}

pub open spec fn xwalk(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, p: Seq<(nat, nat)>) -> bool {
    &&& p.len() >= 1 && start(ds, p[0])
    &&& forall|q: int| 0 <= q < p.len() ==> node(ds, #[trigger] p[q])
    &&& forall|q: int| 0 <= q < p.len() - 1 ==> step(ds, cs, #[trigger] p[q], p[q + 1])
}

/// Some walk that passes through no fn of `cs` ends at `a` (`a` may be one).
pub open spec fn reached(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, a: (nat, nat)) -> bool { exists|p: Seq<(nat, nat)>| #[trigger] xwalk(ds, cs, p) && p.last() == a }

/// `a`'s key (its path without generic arguments) or name is `path`.
pub open spec fn named(ds: Seq<Dump9>, a: (nat, nat), path: Seq<u8>) -> bool {
    inst_of(ds, a).key@ == path || inst_of(ds, a).name@ == path
}

/// No instance of `path` in any dump is reached.
pub open spec fn no_reach(ds: Seq<Dump9>, path: Seq<u8>) -> bool {
    forall|a: (nat, nat)| node(ds, a) && #[trigger] named(ds, a, path) ==> !reached(ds, seq![], a)
}

/// `reach ` and ` unreached\n`, as bytes.
pub open spec fn p_reach() -> Seq<u8> { seq![114u8, 101u8, 97u8, 99u8, 104u8, 32u8] }
pub open spec fn s_unreached() -> Seq<u8> { seq![32u8, 117u8, 110u8, 114u8, 101u8, 97u8, 99u8, 104u8, 101u8, 100u8, 10u8] }

pub open spec fn unreached_line(path: Seq<u8>) -> Seq<u8> { p_reach() + path + s_unreached() }

/// A report line: `reach <path> unreached` for a `path` without `\n` that no walk reaches.
pub open spec fn rline_ok(ds: Seq<Dump9>, l: Seq<u8>) -> bool {
    exists|path: Seq<u8>| l == #[trigger] unreached_line(path) && no_nl(path) && no_reach(ds, path)
}

/// **The claim of `reach_pipeline`'s report** over the dumps' bytes: they decode to `ds`, and the report is lines,
/// each `rline_ok`.
pub open spec fn reach_report_sound(dumps: Seq<Seq<u8>>, out: Seq<u8>) -> bool {
    exists|js: Seq<Json>, ds: Seq<Dump9>, lines: Seq<Seq<u8>>|
        decodes(dumps, js, ds) && out == lines.flatten() && forall|q: int| 0 <= q < lines.len() ==> rline_ok(ds, #[trigger] lines[q])
}

// ------------------------------------------------------------------ numbering and buckets

/// Node `(x, i)`'s number.
pub open spec fn gid(off: Seq<usize>, a: (nat, nat)) -> int { off[a.0 as int] + a.1 }

pub open spec fn nd_node(nd: Seq<(usize, usize)>, g: int) -> (nat, nat) { (nd[g].0 as nat, nd[g].1 as nat) }

/// `nd` lists every node once, in dump order: `nd[g]` is node number `g`.
pub open spec fn numbering(ds: Seq<Dump9>, nd: Seq<(usize, usize)>, off: Seq<usize>) -> bool {
    &&& off.len() == ds.len() && nd.len() <= usize::MAX
    &&& forall|g: int| 0 <= g < nd.len() ==> node(ds, #[trigger] nd_node(nd, g)) && gid(off, nd_node(nd, g)) == g
    &&& forall|a: (nat, nat)| node(ds, a) ==> 0 <= #[trigger] gid(off, a) < nd.len() && nd_node(nd, gid(off, a)) == a
}

/// Node `(x, i)` at `nd[g]`, by the raw rows.
pub open spec fn row_at(ds: Seq<Dump9>, nd: Seq<(usize, usize)>, off: Seq<usize>, g: int) -> bool {
    nd[g].0 < ds.len() && nd[g].1 < ds[nd[g].0 as int].m.insts@.len() && off[nd[g].0 as int] + nd[g].1 == g
}

fn number(ds: &Vec<Dump9>) -> (r: Option<(Vec<(usize, usize)>, Vec<usize>)>)
    ensures r matches Some((nd, off)) ==> numbering(ds@, nd@, off@),
{
    let mut nd: Vec<(usize, usize)> = Vec::new();
    let mut off: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < ds.len()
        invariant
            x <= ds@.len(), off@.len() == x,
            forall|g: int| 0 <= g < nd@.len() ==> (#[trigger] nd@[g]).0 < x && row_at(ds@, nd@, off@, g),
            forall|a: (nat, nat)| node(ds@, a) && a.0 < x ==> 0 <= #[trigger] gid(off@, a) < nd@.len() && nd_node(nd@, gid(off@, a)) == a,
        decreases ds.len() - x,
    {
        let ghost o0 = off@;
        off.push(nd.len());
        proof {
            assert forall|a: (nat, nat)| node(ds@, a) && a.0 < x implies 0 <= #[trigger] gid(off@, a) < nd@.len() && nd_node(nd@, gid(off@, a)) == a by {
                assert(off@[a.0 as int] == o0[a.0 as int]);
                assert(0 <= gid(o0, a) < nd@.len() && nd_node(nd@, gid(o0, a)) == a);
            }
            assert forall|g: int| 0 <= g < nd@.len() implies (#[trigger] nd@[g]).0 <= x && row_at(ds@, nd@, off@, g) by {
                assert(nd@[g].0 < x && row_at(ds@, nd@, o0, g));
                assert(off@[nd@[g].0 as int] == o0[nd@[g].0 as int]);
            }
        }
        let n = ds[x].m.insts.len();
        let mut i: usize = 0;
        while i < n
            invariant
                x < ds@.len(), n == ds@[x as int].m.insts@.len(), i <= n, off@.len() == x + 1, nd@.len() == off@[x as int] + i,
                forall|g: int| 0 <= g < nd@.len() ==> (#[trigger] nd@[g]).0 <= x && row_at(ds@, nd@, off@, g),
                forall|a: (nat, nat)| node(ds@, a) && (a.0 < x || (a.0 == x && a.1 < i)) ==> 0 <= #[trigger] gid(off@, a) < nd@.len()
                    && nd_node(nd@, gid(off@, a)) == a,
            decreases n - i,
        {
            if nd.len() == usize::MAX { return None; }
            let ghost n0 = nd@;
            nd.push((x, i));
            proof {
                assert(nd_node(nd@, n0.len() as int) == (x as nat, i as nat));
                assert forall|g: int| 0 <= g < nd@.len() implies (#[trigger] nd@[g]).0 <= x && row_at(ds@, nd@, off@, g) by {
                    if g < n0.len() { assert(nd@[g] == n0[g]); assert(row_at(ds@, n0, off@, g)); }
                }
                assert forall|a: (nat, nat)| node(ds@, a) && (a.0 < x || (a.0 == x && a.1 < i + 1)) implies 0 <= #[trigger] gid(off@, a) < nd@.len()
                    && nd_node(nd@, gid(off@, a)) == a by {
                    if a.0 < x || a.1 < i { assert(nd_node(nd@, gid(off@, a)) == nd_node(n0, gid(off@, a))); }
                }
            }
            i += 1;
        }
        proof {
            assert forall|a: (nat, nat)| node(ds@, a) && a.0 < x + 1 implies 0 <= #[trigger] gid(off@, a) < nd@.len() && nd_node(nd@, gid(off@, a)) == a by {
                assert(a.0 < x || (a.0 == x && a.1 < n));
            }
        }
        x += 1;
    }
    let len = nd.len();
    proof {
        assert(nd@.len() == len);
        assert forall|g: int| 0 <= g < nd@.len() implies node(ds@, #[trigger] nd_node(nd@, g)) && gid(off@, nd_node(nd@, g)) == g by {
            assert(row_at(ds@, nd@, off@, g));
        }
    }
    Some((nd, off))
}

pub const NB: usize = 65536;

/// The bucket of a name or symbol.
pub open spec fn hb(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { ((hb(s.drop_last()) * 31 + s.last() as nat) % (NB as nat)) as nat }
}

fn x_hb(s: &[u8]) -> (r: usize)
    ensures r == hb(s@), r < NB,
{
    let mut h: usize = 0;
    let mut k: usize = 0;
    while k < s.len()
        invariant k <= s@.len(), h == hb(s@.subrange(0, k as int)), h < NB,
        decreases s.len() - k,
    {
        proof { assert(s@.subrange(0, k + 1).drop_last() =~= s@.subrange(0, k as int)); }
        h = (h * 31 + s[k] as usize) % NB;
        k += 1;
    }
    proof { assert(s@.subrange(0, s@.len() as int) =~= s@); }
    h
}

/// `nb` buckets every node by its name, `mb` every node with a symbol by its symbol.
pub open spec fn buckets(ds: Seq<Dump9>, nd: Seq<(usize, usize)>, off: Seq<usize>, nb: Seq<Vec<usize>>, mb: Seq<Vec<usize>>) -> bool {
    &&& nb.len() == NB && mb.len() == NB
    &&& forall|h: int, t: int| 0 <= h < NB && 0 <= t < nb[h]@.len() ==> #[trigger] nb[h]@[t] < nd.len()
    &&& forall|h: int, t: int| 0 <= h < NB && 0 <= t < mb[h]@.len() ==> #[trigger] mb[h]@[t] < nd.len()
    &&& forall|a: (nat, nat)| #[trigger] node(ds, a) ==> nb[hb(inst_of(ds, a).name@) as int]@.contains(gid(off, a) as usize)
        && (inst_of(ds, a).mangled is Some ==> mb[hb(inst_of(ds, a).mangled->Some_0@) as int]@.contains(gid(off, a) as usize))
}

fn empty_buckets() -> (r: Vec<Vec<usize>>)
    ensures r@.len() == NB, forall|h: int| 0 <= h < NB ==> (#[trigger] r@[h])@.len() == 0,
{
    let mut r: Vec<Vec<usize>> = Vec::new();
    while r.len() < NB
        invariant r@.len() <= NB, forall|h: int| 0 <= h < r@.len() ==> (#[trigger] r@[h])@.len() == 0,
        decreases NB - r.len(),
    {
        r.push(Vec::new());
    }
    r
}

/// `b` with `g` added to bucket `h`.
fn add(b: &mut Vec<Vec<usize>>, h: usize, g: usize)
    requires h < old(b)@.len(),
    ensures final(b)@.len() == old(b)@.len(), final(b)@[h as int]@ == old(b)@[h as int]@.push(g),
        forall|h2: int| 0 <= h2 < old(b)@.len() && h2 != h ==> #[trigger] final(b)@[h2] == old(b)@[h2],
{
    let mut v: Vec<usize> = Vec::new();
    std::mem::swap(&mut v, &mut b[h]);
    v.push(g);
    std::mem::swap(&mut v, &mut b[h]);
}

fn fill_buckets(ds: &Vec<Dump9>, nd: &Vec<(usize, usize)>, off: &Vec<usize>) -> (r: (Vec<Vec<usize>>, Vec<Vec<usize>>))
    requires numbering(ds@, nd@, off@),
    ensures buckets(ds@, nd@, off@, r.0@, r.1@),
{
    let mut nb = empty_buckets();
    let mut mb = empty_buckets();
    let mut g: usize = 0;
    while g < nd.len()
        invariant
            numbering(ds@, nd@, off@), g <= nd@.len(), nb@.len() == NB, mb@.len() == NB,
            forall|h: int, t: int| 0 <= h < NB && 0 <= t < nb@[h]@.len() ==> #[trigger] nb@[h]@[t] < nd@.len(),
            forall|h: int, t: int| 0 <= h < NB && 0 <= t < mb@[h]@.len() ==> #[trigger] mb@[h]@[t] < nd@.len(),
            forall|a: (nat, nat)| #[trigger] node(ds@, a) && gid(off@, a) < g ==> nb@[hb(inst_of(ds@, a).name@) as int]@.contains(gid(off@, a) as usize)
                && (inst_of(ds@, a).mangled is Some ==> mb@[hb(inst_of(ds@, a).mangled->Some_0@) as int]@.contains(gid(off@, a) as usize)),
        decreases nd.len() - g,
    {
        let (x, i) = nd[g];
        proof { assert(node(ds@, nd_node(nd@, g as int))); }
        let inst = &ds[x].m.insts[i];
        let ghost a = nd_node(nd@, g as int);
        let ghost n0 = nb@;
        let ghost m0 = mb@;
        let h = x_hb(inst.name.as_slice());
        add(&mut nb, h, g);
        let hm: Option<usize> = match &inst.mangled { Some(s) => Some(x_hb(s.as_slice())), None => None };
        match hm { Some(hm) => add(&mut mb, hm, g), None => {} }
        proof {
            assert(gid(off@, a) == g);
            assert(nb@[h as int]@.contains(g)) by { assert(nb@[h as int]@[n0[h as int]@.len() as int] == g); }
            assert forall|hh: int, t: int| 0 <= hh < NB && 0 <= t < nb@[hh]@.len() implies #[trigger] nb@[hh]@[t] < nd@.len() by {
                if hh == h && t < n0[hh]@.len() { assert(nb@[hh]@[t] == n0[hh]@[t]); }
            }
            assert forall|hh: int, t: int| 0 <= hh < NB && 0 <= t < mb@[hh]@.len() implies #[trigger] mb@[hh]@[t] < nd@.len() by {
                match hm { Some(q) => { if hh == q && t < m0[hh]@.len() { assert(mb@[hh]@[t] == m0[hh]@[t]); } }, None => {} }
            }
            match hm { Some(q) => { assert(mb@[q as int]@[m0[q as int]@.len() as int] == g); }, None => {} }
            assert forall|b: (nat, nat)| #[trigger] node(ds@, b) && gid(off@, b) < g + 1 implies nb@[hb(inst_of(ds@, b).name@) as int]@.contains(gid(off@, b) as usize)
                && (inst_of(ds@, b).mangled is Some ==> mb@[hb(inst_of(ds@, b).mangled->Some_0@) as int]@.contains(gid(off@, b) as usize)) by {
                if gid(off@, b) < g {
                    let (h1, v) = (hb(inst_of(ds@, b).name@) as int, gid(off@, b) as usize);
                    let t = choose|t: int| 0 <= t < n0[h1]@.len() && n0[h1]@[t] == v;
                    assert(nb@[h1]@[t] == v);
                    if inst_of(ds@, b).mangled is Some {
                        let h2 = hb(inst_of(ds@, b).mangled->Some_0@) as int;
                        let t2 = choose|t2: int| 0 <= t2 < m0[h2]@.len() && m0[h2]@[t2] == v;
                        assert(mb@[h2]@[t2] == v);
                    }
                } else {
                    assert(b == a);
                }
            }
        }
        g += 1;
    }
    (nb, mb)
}

// ------------------------------------------------------------------ starts and successors

/// Every start is marked.
pub open spec fn starts_ok(ds: Seq<Dump9>, off: Seq<usize>, st: Seq<bool>) -> bool {
    forall|a: (nat, nat)| node(ds, a) && #[trigger] start(ds, a) ==> st[gid(off, a)]
}

fn mark_starts(ds: &Vec<Dump9>, nd: &Vec<(usize, usize)>, off: &Vec<usize>) -> (st: Vec<bool>)
    requires numbering(ds@, nd@, off@),
    ensures st@.len() == nd@.len(), starts_ok(ds@, off@, st@),
{
    let mut st: Vec<bool> = Vec::new();
    while st.len() < nd.len()
        invariant st@.len() <= nd@.len(),
        decreases nd.len() - st.len(),
    {
        st.push(false);
    }
    let mut x: usize = 0;
    while x < ds.len()
        invariant
            numbering(ds@, nd@, off@), x <= ds@.len(), st@.len() == nd@.len(),
            forall|a: (nat, nat)| node(ds@, a) && a.0 < x && #[trigger] start(ds@, a) ==> st@[gid(off@, a)],
        decreases ds.len() - x,
    {
        mark_dump(ds, nd, off, x, &mut st);
        x += 1;
    }
    st
}

/// Marks dump `x`'s starts: each entry row's instances, then each instance a static's initializer points at.
fn mark_dump(ds: &Vec<Dump9>, nd: &Vec<(usize, usize)>, off: &Vec<usize>, x: usize, st: &mut Vec<bool>)
    requires numbering(ds@, nd@, off@), x < ds@.len(), old(st)@.len() == nd@.len(),
    ensures final(st)@.len() == nd@.len(), forall|g: int| 0 <= g < nd@.len() && old(st)@[g] ==> #[trigger] final(st)@[g],
        forall|a: (nat, nat)| node(ds@, a) && a.0 == x && #[trigger] start(ds@, a) ==> final(st)@[gid(off@, a)],
{
    let (m, e) = (&ds[x].m, &ds[x].e);
    let n = m.insts.len();
    let mut i: usize = 0;
    while i < n
        invariant
            numbering(ds@, nd@, off@), x < ds@.len(), *m == ds@[x as int].m, *e == ds@[x as int].e, n == m.insts@.len(), i <= n,
            st@.len() == nd@.len(), forall|g: int| 0 <= g < nd@.len() && old(st)@[g] ==> #[trigger] st@[g],
            forall|k: nat| k < i && (match mono_row(*e, m.insts@[k as int].id) { Some(r) => r.entry, None => false }) ==> #[trigger] st@[gid(off@, (x as nat, k))],
        decreases n - i,
    {
        match x_mono_row(e, m.insts[i].id) {
            Some(q) => if e.mono[q].entry {
                proof { assert(node(ds@, (x as nat, i as nat))); assert(0 <= gid(off@, (x as nat, i as nat)) < nd@.len()); }
                st.set(off[x] + i, true);
            },
            None => {},
        }
        i += 1;
    }
    let mut s: usize = 0;
    while s < e.statics.len()
        invariant
            numbering(ds@, nd@, off@), x < ds@.len(), *m == ds@[x as int].m, *e == ds@[x as int].e, n == m.insts@.len(), s <= e.statics@.len(),
            st@.len() == nd@.len(), forall|g: int| 0 <= g < nd@.len() && old(st)@[g] ==> #[trigger] st@[g],
            forall|k: nat| k < n && (match mono_row(*e, m.insts@[k as int].id) { Some(r) => r.entry, None => false }) ==> #[trigger] st@[gid(off@, (x as nat, k))],
            forall|s2: int, k: nat| 0 <= s2 < s && k < n && #[trigger] in_ids(*m, e.statics@[s2].raw@, k) ==> st@[gid(off@, (x as nat, k))],
        decreases e.statics.len() - s,
    {
        let raw = &e.statics[s].raw;
        let mut y: usize = 0;
        while y < raw.len()
            invariant
                numbering(ds@, nd@, off@), x < ds@.len(), *m == ds@[x as int].m, *e == ds@[x as int].e, n == m.insts@.len(), s < e.statics@.len(),
                *raw == e.statics@[s as int].raw, y <= raw@.len(),
                st@.len() == nd@.len(), forall|g: int| 0 <= g < nd@.len() && old(st)@[g] ==> #[trigger] st@[g],
                forall|k: nat| k < n && (match mono_row(*e, m.insts@[k as int].id) { Some(r) => r.entry, None => false }) ==> #[trigger] st@[gid(off@, (x as nat, k))],
                forall|s2: int, k: nat| 0 <= s2 < s && k < n && #[trigger] in_ids(*m, e.statics@[s2].raw@, k) ==> st@[gid(off@, (x as nat, k))],
                forall|y2: int| 0 <= y2 < y ==> (match inst_idx(*m, #[trigger] raw@[y2]) { Some(k) => k < n ==> st@[gid(off@, (x as nat, k))], None => true }),
            decreases raw.len() - y,
        {
            match x_inst_idx(m, raw[y]) {
                Some(k) => {
                    proof { assert(node(ds@, (x as nat, k as nat))); assert(0 <= gid(off@, (x as nat, k as nat)) < nd@.len()); }
                    st.set(off[x] + k, true);
                },
                None => {},
            }
            y += 1;
        }
        proof {
            assert forall|s2: int, k: nat| 0 <= s2 < s + 1 && k < n && #[trigger] in_ids(*m, e.statics@[s2].raw@, k) implies st@[gid(off@, (x as nat, k))] by {
                if s2 == s { let y2 = choose|y2: int| 0 <= y2 < raw@.len() && inst_idx(*m, #[trigger] raw@[y2]) == Some(k); }
            }
        }
        s += 1;
    }
    proof {
        assert forall|a: (nat, nat)| node(ds@, a) && a.0 == x && #[trigger] start(ds@, a) implies st@[gid(off@, a)] by {
            assert(a == (x as nat, a.1));
            if !(match mono_row(*e, m.insts@[a.1 as int].id) { Some(r) => r.entry, None => false }) {
                let s2 = choose|s2: int| 0 <= s2 < e.statics@.len() && #[trigger] in_ids(*m, e.statics@[s2].raw@, a.1);
            }
        }
    }
}

/// Node `g`'s successors include every node a step reaches from it.
pub open spec fn succ_ok(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, nd: Seq<(usize, usize)>, off: Seq<usize>, g: int, c: Seq<usize>) -> bool {
    &&& forall|t: int| 0 <= t < c.len() ==> #[trigger] c[t] < nd.len()
    &&& forall|b: (nat, nat)| node(ds, b) && #[trigger] step(ds, cs, nd_node(nd, g), b) ==> c.contains(gid(off, b) as usize)
}

/// Adds every node of bucket `bk` whose name (`sym` false) or symbol (`sym` true) is `key`.
fn add_same(ds: &Vec<Dump9>, nd: &Vec<(usize, usize)>, off: &Vec<usize>, bk: &Vec<usize>, key: &Vec<u8>, sym: bool, c: &mut Vec<usize>)
    requires numbering(ds@, nd@, off@), forall|t: int| 0 <= t < bk@.len() ==> #[trigger] bk@[t] < nd@.len(),
        forall|t: int| 0 <= t < old(c)@.len() ==> #[trigger] old(c)@[t] < nd@.len(),
    ensures
        forall|t: int| 0 <= t < final(c)@.len() ==> #[trigger] final(c)@[t] < nd@.len(),
        forall|u: usize| old(c)@.contains(u) ==> final(c)@.contains(u),
        forall|b: (nat, nat)| #[trigger] node(ds@, b) && bk@.contains(gid(off@, b) as usize)
            && (if sym { inst_of(ds@, b).mangled is Some && inst_of(ds@, b).mangled->Some_0@ == key@ } else { inst_of(ds@, b).name@ == key@ })
            ==> final(c)@.contains(gid(off@, b) as usize),
{
    let ghost c0 = c@;
    let mut t: usize = 0;
    while t < bk.len()
        invariant
            numbering(ds@, nd@, off@), forall|t2: int| 0 <= t2 < bk@.len() ==> #[trigger] bk@[t2] < nd@.len(), t <= bk@.len(),
            forall|t2: int| 0 <= t2 < c@.len() ==> #[trigger] c@[t2] < nd@.len(),
            forall|u: usize| c0.contains(u) ==> c@.contains(u),
            forall|t2: int| 0 <= t2 < t && (if sym { inst_of(ds@, nd_node(nd@, #[trigger] bk@[t2] as int)).mangled is Some
                && inst_of(ds@, nd_node(nd@, bk@[t2] as int)).mangled->Some_0@ == key@ } else { inst_of(ds@, nd_node(nd@, bk@[t2] as int)).name@ == key@ })
                ==> c@.contains(bk@[t2]),
        decreases bk.len() - t,
    {
        let g2 = bk[t];
        let (y, k) = nd[g2];
        proof { assert(node(ds@, nd_node(nd@, g2 as int))); }
        let inst = &ds[y].m.insts[k];
        let hit = if sym {
            match &inst.mangled { Some(s) => bytes_eq(s.as_slice(), key.as_slice()), None => false }
        } else {
            bytes_eq(inst.name.as_slice(), key.as_slice())
        };
        let ghost cc = c@;
        if hit {
            c.push(g2);
            proof { assert(c@[cc.len() as int] == g2); }
        }
        proof {
            assert forall|u: usize| cc.contains(u) implies c@.contains(u) by {
                if hit { let q = choose|q: int| 0 <= q < cc.len() && cc[q] == u; assert(c@[q] == u); }
            }
        }
        t += 1;
    }
    proof {
        assert forall|b: (nat, nat)| #[trigger] node(ds@, b) && bk@.contains(gid(off@, b) as usize)
            && (if sym { inst_of(ds@, b).mangled is Some && inst_of(ds@, b).mangled->Some_0@ == key@ } else { inst_of(ds@, b).name@ == key@ })
            implies c@.contains(gid(off@, b) as usize) by {
            let t2 = choose|t2: int| 0 <= t2 < bk@.len() && bk@[t2] == gid(off@, b) as usize;
            assert(0 <= gid(off@, b) < nd@.len() && nd_node(nd@, gid(off@, b)) == b);
            assert(bk@[t2] as int == gid(off@, b));
            assert(nd_node(nd@, bk@[t2] as int) == b);
        }
    }
}

/// Node `g`'s successors: its dump's collector edges, and every node of the same name or symbol.
fn succs(ds: &Vec<Dump9>, Ghost(cs): Ghost<Seq<Seq<u8>>>, nd: &Vec<(usize, usize)>, off: &Vec<usize>, nb: &Vec<Vec<usize>>, mb: &Vec<Vec<usize>>, g: usize) -> (c: Vec<usize>)
    requires numbering(ds@, nd@, off@), buckets(ds@, nd@, off@, nb@, mb@), g < nd@.len(),
    ensures succ_ok(ds@, cs, nd@, off@, g as int, c@),
{
    let (x, i) = nd[g];
    let ghost a = nd_node(nd@, g as int);
    proof { assert(node(ds@, a)); }
    let es = x_succs(ds, x, i);
    let mut c: Vec<usize> = Vec::new();
    let mut t: usize = 0;
    while t < es.len()
        invariant
            numbering(ds@, nd@, off@), x < ds@.len(), forall|t2: int| 0 <= t2 < es@.len() ==> #[trigger] es@[t2] < ds@[x as int].m.insts@.len(),
            t <= es@.len(), forall|t2: int| 0 <= t2 < c@.len() ==> #[trigger] c@[t2] < nd@.len(),
            forall|t2: int| 0 <= t2 < t ==> c@.contains(#[trigger] gid(off@, (x as nat, es@[t2] as nat)) as usize),
        decreases es.len() - t,
    {
        proof { assert(node(ds@, (x as nat, es@[t as int] as nat))); assert(0 <= gid(off@, (x as nat, es@[t as int] as nat)) < nd@.len()); }
        let ghost cc = c@;
        c.push(off[x] + es[t]);
        proof {
            assert(c@[cc.len() as int] == gid(off@, (x as nat, es@[t as int] as nat)) as usize);
            assert forall|t2: int| 0 <= t2 < t + 1 implies c@.contains(#[trigger] gid(off@, (x as nat, es@[t2] as nat)) as usize) by {
                if t2 < t { let q = choose|q: int| 0 <= q < cc.len() && cc[q] == gid(off@, (x as nat, es@[t2] as nat)) as usize; assert(c@[q] == cc[q]); }
            }
        }
        t += 1;
    }
    let ghost c1 = c@;
    let inst = &ds[x].m.insts[i];
    let h = x_hb(inst.name.as_slice());
    add_same(ds, nd, off, &nb[h], &inst.name, false, &mut c);
    proof {
        assert forall|b: (nat, nat)| #[trigger] node(ds@, b) && inst_of(ds@, b).name@ == inst_of(ds@, a).name@ implies c@.contains(gid(off@, b) as usize) by {
            assert(nb@[h as int]@.contains(gid(off@, b) as usize));
        }
    }
    let ghost c2 = c@;
    if let Some(sy) = &inst.mangled {
        let hm = x_hb(sy.as_slice());
        add_same(ds, nd, off, &mb[hm], sy, true, &mut c);
        proof {
            assert forall|b: (nat, nat)| #[trigger] node(ds@, b) && inst_of(ds@, b).mangled is Some && inst_of(ds@, b).mangled->Some_0@ == sy@
                implies c@.contains(gid(off@, b) as usize) by {
                assert(mb@[hm as int]@.contains(gid(off@, b) as usize));
            }
        }
    }
    proof {
        assert forall|u: usize| c1.contains(u) implies c@.contains(u) by { assert(c2.contains(u)); }
        assert forall|b: (nat, nat)| node(ds@, b) && #[trigger] step(ds@, cs, nd_node(nd@, g as int), b) implies c@.contains(gid(off@, b) as usize) by {
            assert(nd_node(nd@, g as int) == a);
            if a.0 == b.0 && edge(ds@, a.0, a.1, b.1) {
                assert(es@.contains(b.1 as usize));
                let t2 = choose|t2: int| 0 <= t2 < es@.len() && es@[t2] == b.1 as usize;
                assert(c1.contains(gid(off@, (x as nat, es@[t2] as nat)) as usize));
                assert((x as nat, es@[t2] as nat) == b);
            } else if inst_of(ds@, a).name@ == inst_of(ds@, b).name@ {
                assert(c2.contains(gid(off@, b) as usize));
            } else {
                assert(inst_of(ds@, a).mangled is Some);
            }
        }
    }
    c
}

// ------------------------------------------------------------------ the search

/// Every node on a walk is visited: a start is, and a visited node's successors are.
proof fn lemma_walk_vis(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, nd: Seq<(usize, usize)>, off: Seq<usize>, succ: Seq<Vec<usize>>, vis: Seq<bool>,
    order: Seq<usize>, p: Seq<(nat, nat)>, q: int)
    requires
        numbering(ds, nd, off), xwalk(ds, cs, p), 0 <= q < p.len(), succ.len() == nd.len(), vis.len() == nd.len(),
        forall|g: int| 0 <= g < nd.len() ==> succ_ok(ds, cs, nd, off, g, #[trigger] succ[g]@),
        forall|a: (nat, nat)| node(ds, a) && #[trigger] start(ds, a) ==> vis[gid(off, a)],
        forall|k: int| 0 <= k < vis.len() && #[trigger] vis[k] ==> order.contains(k as usize),
        forall|qq: int| 0 <= qq < order.len() ==> (#[trigger] order[qq]) < nd.len(),
        forall|qq: int, t: int| 0 <= qq < order.len() && 0 <= t < succ[order[qq] as int]@.len() ==> #[trigger] vis[succ[order[qq] as int]@[t] as int],
    ensures vis[gid(off, p[q])],
    decreases q,
{
    assert(node(ds, p[q]));
    if q == 0 {
        assert(start(ds, p[0]));
    } else {
        lemma_walk_vis(ds, cs, nd, off, succ, vis, order, p, q - 1);
        let (a, b) = (p[q - 1], p[q]);
        assert(step(ds, cs, p[q - 1], p[q - 1 + 1]));
        assert(node(ds, a));
        let ga = gid(off, a);
        assert(order.contains(ga as usize));
        let qq = choose|qq: int| 0 <= qq < order.len() && order[qq] == ga as usize;
        assert(nd_node(nd, ga) == a);
        assert(succ_ok(ds, cs, nd, off, ga, succ[ga]@));
        assert(step(ds, cs, nd_node(nd, ga), b));
        assert(succ[ga]@.contains(gid(off, b) as usize));
        let t = choose|t: int| 0 <= t < succ[ga]@.len() && succ[ga]@[t] == gid(off, b) as usize;
        assert(0 <= ga < nd.len());
        assert(order[qq] as int == ga);
        assert(node(ds, b));
        assert(0 <= gid(off, b) < nd.len());
        assert(vis[succ[order[qq] as int]@[t] as int]);
        assert(succ[order[qq] as int]@[t] as int == gid(off, b));
    }
}

/// Breadth-first from every start over `succ`: every reached node is visited.
pub fn search(ds: &Vec<Dump9>, Ghost(cs): Ghost<Seq<Seq<u8>>>, nd: &Vec<(usize, usize)>, off: &Vec<usize>, succ: &Vec<Vec<usize>>, st: Vec<bool>) -> (vis: Vec<bool>)
    requires numbering(ds@, nd@, off@), succ@.len() == nd@.len(), st@.len() == nd@.len(), starts_ok(ds@, off@, st@),
        forall|g: int| 0 <= g < nd@.len() ==> succ_ok(ds@, cs, nd@, off@, g, #[trigger] succ@[g]@),
    ensures vis@.len() == nd@.len(), forall|a: (nat, nat)| node(ds@, a) && #[trigger] reached(ds@, cs, a) ==> vis@[gid(off@, a)],
{
    let n = nd.len();
    let vis = st;
    let mut vis = vis;
    let mut order: Vec<usize> = Vec::new();
    let ghost mut vs: Set<int> = Set::empty();
    let mut z: usize = 0;
    while z < n
        invariant
            n == nd@.len(), vis@.len() == n, z <= n, vs.finite(), order@.len() == vs.len(),
            forall|k: int| #[trigger] vs.contains(k) <==> (0 <= k < z && vis@[k]),
            forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q]) < z && vis@[order@[q] as int],
            forall|k: int| 0 <= k < z && #[trigger] vis@[k] ==> order@.contains(k as usize),
        decreases n - z,
    {
        if vis[z] {
            let ghost o = order@;
            order.push(z);
            proof {
                assert(!vs.contains(z as int));
                vs = vs.insert(z as int);
                assert(order@[o.len() as int] == z);
                assert forall|q: int| 0 <= q < order@.len() implies (#[trigger] order@[q]) < z + 1 && vis@[order@[q] as int] by {
                    if q < o.len() { assert(order@[q] == o[q]); }
                }
                assert forall|k: int| 0 <= k < z + 1 && #[trigger] vis@[k] implies order@.contains(k as usize) by {
                    if k < z { let q = choose|q: int| 0 <= q < o.len() && o[q] == k as usize; assert(order@[q] == o[q]); }
                }
            }
        }
        z += 1;
    }
    let mut h: usize = 0;
    while h < order.len()
        invariant
            numbering(ds@, nd@, off@), n == nd@.len(), succ@.len() == n, vis@.len() == n, h <= order@.len(),
            forall|g: int| 0 <= g < n ==> succ_ok(ds@, cs, nd@, off@, g, #[trigger] succ@[g]@),
            forall|a: (nat, nat)| node(ds@, a) && #[trigger] start(ds@, a) ==> vis@[gid(off@, a)],
            vs.finite(), order@.len() == vs.len(), forall|k: int| #[trigger] vs.contains(k) <==> (0 <= k < n && vis@[k]),
            forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q]) < n && vis@[order@[q] as int],
            forall|k: int| 0 <= k < n && #[trigger] vis@[k] ==> order@.contains(k as usize),
            forall|q: int, t: int| 0 <= q < h && 0 <= t < succ@[order@[q] as int]@.len() ==> #[trigger] vis@[succ@[order@[q] as int]@[t] as int],
        decreases n - h,
    {
        proof {
            vstd::set_lib::lemma_int_range(0, n as int);
            assert(vs.subset_of(vstd::set_lib::set_int_range(0, n as int)));
            vstd::set_lib::lemma_len_subset(vs, vstd::set_lib::set_int_range(0, n as int));
        }
        let j = order[h];
        let s = &succ[j];
        let mut t: usize = 0;
        while t < s.len()
            invariant
                numbering(ds@, nd@, off@), n == nd@.len(), succ@.len() == n, vis@.len() == n, h < order@.len(), j == order@[h as int],
                *s == succ@[j as int], t <= s@.len(),
                forall|g: int| 0 <= g < n ==> succ_ok(ds@, cs, nd@, off@, g, #[trigger] succ@[g]@),
                forall|a: (nat, nat)| node(ds@, a) && #[trigger] start(ds@, a) ==> vis@[gid(off@, a)],
                vs.finite(), order@.len() == vs.len(), forall|k: int| #[trigger] vs.contains(k) <==> (0 <= k < n && vis@[k]),
                forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q]) < n && vis@[order@[q] as int],
                forall|k: int| 0 <= k < n && #[trigger] vis@[k] ==> order@.contains(k as usize),
                forall|q: int, tt: int| 0 <= q < h && 0 <= tt < succ@[order@[q] as int]@.len() ==> #[trigger] vis@[succ@[order@[q] as int]@[tt] as int],
                forall|tt: int| 0 <= tt < t ==> #[trigger] vis@[s@[tt] as int],
            decreases s.len() - t,
        {
            proof { assert(succ_ok(ds@, cs, nd@, off@, j as int, succ@[j as int]@)); }
            let k = s[t];
            if !vis[k] {
                let ghost o = order@;
                let ghost v0 = vis@;
                vis.set(k, true);
                order.push(k);
                proof {
                    assert(!vs.contains(k as int));
                    vs = vs.insert(k as int);
                    assert(order@[o.len() as int] == k);
                    assert forall|kk: int| #[trigger] vs.contains(kk) <==> (0 <= kk < n && vis@[kk]) by {}
                    assert forall|q: int| 0 <= q < order@.len() implies (#[trigger] order@[q]) < n && vis@[order@[q] as int] by {
                        if q < o.len() { assert(order@[q] == o[q]); }
                    }
                    assert forall|kk: int| 0 <= kk < n && #[trigger] vis@[kk] implies order@.contains(kk as usize) by {
                        if kk != k as int {
                            assert(v0[kk]);
                            let q = choose|q: int| 0 <= q < o.len() && o[q] == kk as usize;
                            assert(order@[q] == kk as usize);
                        } else {
                            assert(order@[o.len() as int] == kk as usize);
                        }
                    }
                    assert forall|q: int, tt: int| 0 <= q < h && 0 <= tt < succ@[order@[q] as int]@.len() implies #[trigger] vis@[succ@[order@[q] as int]@[tt] as int] by {
                        assert(order@[q] == o[q]);
                        assert(v0[succ@[o[q] as int]@[tt] as int]);
                    }
                    assert forall|a: (nat, nat)| node(ds@, a) && #[trigger] start(ds@, a) implies vis@[gid(off@, a)] by {
                        assert(v0[gid(off@, a)]);
                    }
                    assert forall|tt: int| 0 <= tt < t implies #[trigger] vis@[s@[tt] as int] by { assert(v0[s@[tt] as int]); }
                }
            }
            t += 1;
        }
        h += 1;
    }
    proof {
        assert forall|a: (nat, nat)| node(ds@, a) && #[trigger] reached(ds@, cs, a) implies vis@[gid(off@, a)] by {
            let p = choose|p: Seq<(nat, nat)>| #[trigger] xwalk(ds@, cs, p) && p.last() == a;
            lemma_walk_vis(ds@, cs, nd@, off@, succ@, vis@, order@, p, p.len() - 1);
        }
    }
    vis
}

/// Whether node `(x, i)` is one of `cs`.
fn x_stops(ds: &Vec<Dump9>, cs: &Vec<Vec<u8>>, x: usize, i: usize) -> (r: bool)
    requires node(ds@, (x as nat, i as nat)),
    ensures r == stops(ds@, views(cs@), (x as nat, i as nat)),
{
    let inst = &ds[x].m.insts[i];
    let mut c: usize = 0;
    while c < cs.len()
        invariant c <= cs@.len(), node(ds@, (x as nat, i as nat)), *inst == inst_of(ds@, (x as nat, i as nat)),
            forall|c2: int| 0 <= c2 < c ==> !named(ds@, (x as nat, i as nat), #[trigger] views(cs@)[c2]),
        decreases cs.len() - c,
    {
        if bytes_eq(inst.key.as_slice(), cs[c].as_slice()) || bytes_eq(inst.name.as_slice(), cs[c].as_slice()) {
            proof { assert(named(ds@, (x as nat, i as nat), views(cs@)[c as int])); }
            return true;
        }
        c += 1;
    }
    false
}

/// Every node's successors (`succs`); none for a fn of `cs`.
fn all_succs(ds: &Vec<Dump9>, cs: &Vec<Vec<u8>>, nd: &Vec<(usize, usize)>, off: &Vec<usize>, nb: &Vec<Vec<usize>>, mb: &Vec<Vec<usize>>) -> (r: Vec<Vec<usize>>)
    requires numbering(ds@, nd@, off@), buckets(ds@, nd@, off@, nb@, mb@),
    ensures r@.len() == nd@.len(), forall|g: int| 0 <= g < nd@.len() ==> succ_ok(ds@, views(cs@), nd@, off@, g, #[trigger] r@[g]@),
{
    let mut r: Vec<Vec<usize>> = Vec::new();
    while r.len() < nd.len()
        invariant numbering(ds@, nd@, off@), buckets(ds@, nd@, off@, nb@, mb@), r@.len() <= nd@.len(),
            forall|g: int| 0 <= g < r@.len() ==> succ_ok(ds@, views(cs@), nd@, off@, g, #[trigger] r@[g]@),
        decreases nd.len() - r.len(),
    {
        let (x, i) = nd[r.len()];
        proof { assert(node(ds@, nd_node(nd@, r@.len() as int))); }
        let c = if x_stops(ds, cs, x, i) { Vec::new() } else { succs(ds, Ghost(views(cs@)), nd, off, nb, mb, r.len()) };
        r.push(c);
    }
    r
}

/// Whether some visited node is `path`'s.
pub fn any_named(ds: &Vec<Dump9>, nd: &Vec<(usize, usize)>, off: &Vec<usize>, vis: &Vec<bool>, path: &[u8]) -> (r: bool)
    requires numbering(ds@, nd@, off@), vis@.len() == nd@.len(),
    ensures !r ==> forall|a: (nat, nat)| node(ds@, a) && #[trigger] named(ds@, a, path@) ==> !vis@[gid(off@, a)],
{
    let mut g: usize = 0;
    while g < nd.len()
        invariant numbering(ds@, nd@, off@), vis@.len() == nd@.len(), g <= nd@.len(),
            forall|g2: int| 0 <= g2 < g && #[trigger] vis@[g2] ==> !named(ds@, nd_node(nd@, g2), path@),
        decreases nd.len() - g,
    {
        if vis[g] {
            let (x, i) = nd[g];
            proof { assert(node(ds@, nd_node(nd@, g as int))); }
            let inst = &ds[x].m.insts[i];
            if bytes_eq(inst.key.as_slice(), path) || bytes_eq(inst.name.as_slice(), path) { return true; }
        }
        g += 1;
    }
    proof {
        assert forall|a: (nat, nat)| node(ds@, a) && #[trigger] named(ds@, a, path@) implies !vis@[gid(off@, a)] by {
            assert(nd_node(nd@, gid(off@, a)) == a);
        }
    }
    false
}

// ------------------------------------------------------------------ the pipeline

/// The dumps, decoded.
pub fn load(dumps: &Vec<Vec<u8>>) -> (r: Result<(Vec<Dump9>, Ghost<Seq<Json>>), Vec<u8>>)
    ensures r matches Ok((ds, js)) ==> decodes(views(dumps@), js@, ds@),
{
    let mut ds: Vec<Dump9> = Vec::new();
    let ghost mut js: Seq<Json> = Seq::empty();
    let mut x: usize = 0;
    while x < dumps.len()
        invariant x <= dumps@.len(), ds@.len() == x, js.len() == x,
            forall|y: int| 0 <= y < x ==> #[trigger] print(js[y]) == dumps@[y]@ && decode_crate(js[y], ds@[y].m) && decode_e9(js[y], ds@[y].e),
        decreases dumps.len() - x,
    {
        let j = match parse(dumps[x].as_slice()) { Some(j) => j, None => { return Err(cat(b"reach: a dump is not JSON in the dump's subset", b"")); } };
        let ghost jj = j;
        let (m, o) = match decode_parts(j) { Some(p) => p, None => { return Err(cat(b"reach: a dump does not decode as a MIR crate", b"")); } };
        let e = match dec_e9(Ghost(jj), o) { Some(e) => e, None => { return Err(cat(b"reach: a dump's e9 record does not decode", b"")); } };
        let ghost d0 = ds@;
        let ghost j0 = js;
        ds.push(Dump9 { m, e });
        proof {
            js = js.push(jj);
            assert forall|y: int| 0 <= y < x + 1 implies #[trigger] print(js[y]) == dumps@[y]@ && decode_crate(js[y], ds@[y].m) && decode_e9(js[y], ds@[y].e) by {
                if y < x { assert(js[y] == j0[y]); assert(ds@[y] == d0[y]); }
            }
        }
        x += 1;
    }
    proof {
        assert(views(dumps@).len() == dumps@.len());
        assert forall|y: int| 0 <= y < views(dumps@).len() implies #[trigger] print(js[y]) == views(dumps@)[y]
            && decode_crate(js[y], ds@[y].m) && decode_e9(js[y], ds@[y].e) by { assert(views(dumps@)[y] == dumps@[y]@); }
    }
    Ok((ds, Ghost(js)))
}

/// The nodes numbered, and which of them a walk that stops at `cs` reaches (more may be marked).
pub fn visited(ds: &Vec<Dump9>, cs: &Vec<Vec<u8>>) -> (r: Result<(Vec<(usize, usize)>, Vec<usize>, Vec<bool>), Vec<u8>>)
    ensures r matches Ok((nd, off, vis)) ==> numbering(ds@, nd@, off@) && vis@.len() == nd@.len()
        && forall|b: (nat, nat)| node(ds@, b) && #[trigger] reached(ds@, views(cs@), b) ==> vis@[gid(off@, b)],
{
    let (nd, off) = match number(ds) { Some(p) => p, None => { return Err(cat(b"reach: too many instances", b"")); } };
    let (nb, mb) = fill_buckets(ds, &nd, &off);
    let st = mark_starts(ds, &nd, &off);
    let succ = all_succs(ds, cs, &nd, &off, &nb, &mb);
    let vis = search(ds, Ghost(views(cs@)), &nd, &off, &succ, st);
    Ok((nd, off, vis))
}

/// **The reach pipeline.** The shipped build's dumps and a list of paths (one per line) in; out, one line
/// `reach <path> unreached` per listed path no walk reaches (`reach_report_sound`), or why there is no report.
pub fn reach_pipeline(dumps: &Vec<Vec<u8>>, paths: &[u8]) -> (r: Result<Vec<u8>, Vec<u8>>)
    ensures r matches Ok(out) ==> reach_report_sound(views(dumps@), out@),
{
    let (ds, Ghost(js)) = match load(dumps) { Ok(p) => p, Err(e) => { return Err(e); } };
    let none: Vec<Vec<u8>> = Vec::new();
    proof { assert(views(none@) =~= seq![]); }
    let (nd, off, vis) = match visited(&ds, &none) { Ok(p) => p, Err(e) => { return Err(e); } };
    // one path per line; a line reached or empty gets no report line
    let mut ls: Vec<Vec<u8>> = Vec::new();
    let mut a: usize = 0;
    while a < paths.len()
        invariant a <= paths@.len(), forall|q: int| 0 <= q < ls@.len() ==> rline_ok(ds@, #[trigger] ls@[q]@),
            numbering(ds@, nd@, off@), vis@.len() == nd@.len(),
            forall|b: (nat, nat)| node(ds@, b) && #[trigger] reached(ds@, seq![], b) ==> vis@[gid(off@, b)],
        decreases paths.len() - a,
    {
        let mut z = a;
        while z < paths.len() && paths[z] != 10u8
            invariant a <= z <= paths@.len(),
            decreases paths.len() - z,
        {
            z += 1;
        }
        let p = vstd::slice::slice_subrange(paths, a, z);
        if p.len() > 0 && !has_nl(p) && !any_named(&ds, &nd, &off, &vis, p) {
            let mut l: Vec<u8> = Vec::new();
            l.push(114u8); l.push(101u8); l.push(97u8); l.push(99u8); l.push(104u8); l.push(32u8);
            put(&mut l, p);
            l.push(32u8); l.push(117u8); l.push(110u8); l.push(114u8); l.push(101u8); l.push(97u8); l.push(99u8); l.push(104u8);
            l.push(101u8); l.push(100u8); l.push(10u8);
            proof {
                assert(l@ =~= unreached_line(p@));
                assert forall|b: (nat, nat)| node(ds@, b) && #[trigger] named(ds@, b, p@) implies !reached(ds@, seq![], b) by {}
                assert(no_reach(ds@, p@));
                assert(rline_ok(ds@, l@));
            }
            let ghost l0 = ls@;
            ls.push(l);
            proof {
                assert forall|q: int| 0 <= q < ls@.len() implies rline_ok(ds@, #[trigger] ls@[q]@) by {
                    if q < l0.len() { assert(ls@[q] == l0[q]); }
                }
            }
        }
        a = if z < paths.len() { z + 1 } else { z };
    }
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), out@ == views(ls@).subrange(0, k as int).flatten_alt(),
        decreases ls.len() - k,
    {
        put(&mut out, ls[k].as_slice());
        k += 1;
        proof { assert(views(ls@).subrange(0, k as int).drop_last() =~= views(ls@).subrange(0, k - 1)); }
    }
    proof {
        let lines = views(ls@);
        assert(lines.subrange(0, ls@.len() as int) =~= lines);
        lines.lemma_flatten_and_flatten_alt_are_equivalent();
        assert forall|q: int| 0 <= q < lines.len() implies rline_ok(ds@, #[trigger] lines[q]) by { assert(lines[q] == ls@[q]@); }
        assert(out@ == lines.flatten());
    }
    Ok(out)
}

} // verus!
