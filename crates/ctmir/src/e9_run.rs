//! E9's run: per dump, the stub flags, edges and local verdicts of every instance, then a walk from every
//! codegenned instance (`bfs`), and the report with its statement (`e9_pipeline` ensures `e9_report_sound`).
#[allow(unused_imports)]
use crate::e9::*;
use crate::e9_check::*;
#[allow(unused_imports)]
use crate::e9_rec::*;
use crate::json::parse;
#[allow(unused_imports)]
use crate::json::*;
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
use crate::look::x_inst_idx;
#[allow(unused_imports)]
use crate::mir::*;
use crate::pipeline::cat;
#[cfg(verus_keep_ghost)]
use crate::policy::starts;
#[cfg(verus_keep_ghost)]
use crate::rel::views;
use crate::schema::decode_parts;
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
use crate::text::{has_nl, put};
#[cfg(verus_keep_ghost)]
use crate::text::no_nl;
#[cfg(verus_keep_ghost)]
use crate::sem::inst_idx;
use vstd::prelude::*;

verus! {

/// Every instance a walk from `insts[i]` reaches is visited by a breadth-first search over `succ` restricted to
/// non-stubs; `None` if none of them is `bad`, else the first bad one found.
fn bfs(Ghost(ds): Ghost<Seq<Dump9>>, Ghost(x): Ghost<nat>, i: usize, succ: &Vec<Vec<usize>>, stubs: &Vec<bool>, bad: &Vec<bool>,
    Ghost(why): Ghost<Seq<Option<&'static [u8]>>>) -> (r: Option<usize>)
    requires roots_pre(ds, x, succ@, stubs@, bad@, why), i < succ@.len(), !stubs@[i as int],
    ensures
        r is None ==> !stub(ds, x, i as nat) && forall|p: Seq<nat>| #[trigger] walk(ds, x, p) && p[0] == i ==> local_ok(ds, x, p.last()),
        r matches Some(c) ==> c < succ@.len(),
{
    reveal(roots_pre);
    let n = succ.len();
    if bad[i] { return Some(i); }
    let mut vis: Vec<bool> = Vec::new();
    let mut z: usize = 0;
    while z < n
        invariant z <= n, vis@.len() == z, forall|q: int| 0 <= q < z ==> !vis@[q],
        decreases n - z,
    {
        vis.push(false);
        z += 1;
    }
    vis.set(i, true);
    let mut order: Vec<usize> = Vec::new();
    order.push(i);
    let ghost mut vs: Set<int> = Set::empty().insert(i as int);
    proof {
        assert(order@[0] == i);
        assert forall|k: int| vs.contains(k) <==> (0 <= k < n && vis@[k]) by {}
    }
    let mut h: usize = 0;
    while h < order.len()
        invariant
            n == succ@.len(), vis@.len() == n, h <= order@.len(), vis@[i as int],
            vs.finite(), order@.len() == vs.len(), forall|k: int| #[trigger] vs.contains(k) <==> (0 <= k < n && vis@[k]),
            forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q]) < n && vis@[order@[q] as int],
            forall|k: int| 0 <= k < n && #[trigger] vis@[k] ==> !stubs@[k] && !bad@[k] && order@.contains(k as usize),
            forall|q: int, t: int| 0 <= q < h && 0 <= t < succ@[order@[q] as int]@.len() && !stubs@[succ@[order@[q] as int]@[t] as int]
                ==> #[trigger] vis@[succ@[order@[q] as int]@[t] as int],
            x < ds.len(), succ@.len() == ds[x as int].m.insts@.len(), stubs@.len() == n, bad@.len() == n, !stubs@[i as int], !bad@[i as int],
            forall|j: int, t: int| 0 <= j < succ@.len() && 0 <= t < succ@[j]@.len() ==> #[trigger] succ@[j]@[t] < succ@.len(),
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
                n == succ@.len(), vis@.len() == n, h < order@.len(), j == order@[h as int], s == succ@[j as int], t <= s@.len(), vis@[i as int],
                vs.finite(), order@.len() == vs.len(), forall|k: int| #[trigger] vs.contains(k) <==> (0 <= k < n && vis@[k]),
                forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q]) < n && vis@[order@[q] as int],
                forall|k: int| 0 <= k < n && #[trigger] vis@[k] ==> !stubs@[k] && !bad@[k] && order@.contains(k as usize),
                forall|q: int, tt: int| 0 <= q < h && 0 <= tt < succ@[order@[q] as int]@.len() && !stubs@[succ@[order@[q] as int]@[tt] as int]
                    ==> #[trigger] vis@[succ@[order@[q] as int]@[tt] as int],
                forall|tt: int| 0 <= tt < t && !stubs@[s@[tt] as int] ==> #[trigger] vis@[s@[tt] as int],
                x < ds.len(), succ@.len() == ds[x as int].m.insts@.len(), stubs@.len() == n, bad@.len() == n, !stubs@[i as int], !bad@[i as int],
                forall|jj: int, tt: int| 0 <= jj < succ@.len() && 0 <= tt < succ@[jj]@.len() ==> #[trigger] succ@[jj]@[tt] < succ@.len(),
            decreases s.len() - t,
        {
            let k = s[t];
            if !stubs[k] && !vis[k] {
                if bad[k] { return Some(k); }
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
                    assert forall|kk: int| 0 <= kk < n && #[trigger] vis@[kk] implies !stubs@[kk] && !bad@[kk] && order@.contains(kk as usize) by {
                        if kk != k as int {
                            assert(v0[kk]);
                            let q = choose|q: int| 0 <= q < o.len() && o[q] == kk as usize;
                            assert(order@[q] == kk as usize);
                        } else {
                            assert(order@[o.len() as int] == kk as usize);
                        }
                    }
                }
            }
            t += 1;
        }
        h += 1;
    }
    proof {
        assert forall|p: Seq<nat>| #[trigger] walk(ds, x, p) && p[0] == i implies local_ok(ds, x, p.last()) by {
            lemma_walk_vis(ds, x, p, p.len() - 1, i, succ@, stubs@, vis@, order@);
            assert(vis@[p[p.len() - 1] as int]);
        }
    }
    None
}

/// Induction along a walk: each instance on it is visited.
proof fn lemma_walk_vis(ds: Seq<Dump9>, x: nat, p: Seq<nat>, q: int, i: usize, succ: Seq<Vec<usize>>, stubs: Seq<bool>, vis: Seq<bool>,
    order: Seq<usize>)
    requires
        walk(ds, x, p), p[0] == i, 0 <= q < p.len(), vis.len() == succ.len(), stubs.len() == succ.len(), vis[i as int],
        succ.len() == ds[x as int].m.insts@.len(), succ.len() <= usize::MAX,
        forall|k: int| 0 <= k < stubs.len() ==> stubs[k] == stub(ds, x, k as nat),
        forall|j: nat, k: nat| j < succ.len() && k < succ.len() && #[trigger] edge(ds, x, j, k) ==> succ[j as int]@.contains(k as usize),
        forall|k: int| 0 <= k < vis.len() && #[trigger] vis[k] ==> order.contains(k as usize),
        forall|qq: int, t: int| 0 <= qq < order.len() && 0 <= t < succ[order[qq] as int]@.len() && !stubs[succ[order[qq] as int]@[t] as int]
            ==> #[trigger] vis[succ[order[qq] as int]@[t] as int],
    ensures vis[p[q] as int],
    decreases q,
{
    if q > 0 {
        lemma_walk_vis(ds, x, p, q - 1, i, succ, stubs, vis, order);
        let a = p[q - 1];
        let b = p[q];
        assert(edge(ds, x, p[q - 1], p[q - 1 + 1]));
        assert(succ[a as int]@.contains(b as usize));
        let t = choose|t: int| 0 <= t < succ[a as int]@.len() && succ[a as int]@[t] == b as usize;
        assert(order.contains(a as usize));
        let qq = choose|qq: int| 0 <= qq < order.len() && order[qq] == a as usize;
        assert(order[qq] as int == a as int);
        assert(!stub(ds, x, b));
        assert(stubs[b as int] == stub(ds, x, (b as int) as nat));
        assert(succ[order[qq] as int]@[t] as int == b as int);
        assert(vis[succ[order[qq] as int]@[t] as int]);
    }
}

// ------------------------------------------------------------------ report lines

/// The lines of an E9 report: each `line9_ok`.
pub open spec fn lines_ok(ds: Seq<Dump9>, a: Seq<Vec<u8>>) -> bool {
    forall|k: int| 0 <= k < a.len() ==> line9_ok(ds, #[trigger] a[k]@)
}

/// Pushes the prefix `p_e9` (0), `p_entry` (1) or `p_at` (2).
fn put_pre(l: &mut Vec<u8>, kind: u8)
    ensures final(l)@ == old(l)@ + pre_of(kind),
{
    let ghost o = l@;
    l.push(101u8); l.push(57u8);
    if kind == 0 { l.push(32u8); }
    else if kind == 1 { l.push(45u8); l.push(101u8); l.push(110u8); l.push(116u8); l.push(114u8); l.push(121u8); l.push(32u8); }
    else if kind == 2 { l.push(45u8); l.push(97u8); l.push(116u8); l.push(32u8); }
    else if kind == 3 {
        l.push(45u8); l.push(115u8); l.push(116u8); l.push(97u8); l.push(116u8); l.push(105u8); l.push(99u8); l.push(32u8);
    }
    else if kind == 4 { l.push(45u8); l.push(97u8); l.push(115u8); l.push(109u8); l.push(32u8); }
    else if kind == 5 { l.push(45u8); l.push(108u8); l.push(101u8); l.push(120u8); l.push(32u8); }
    else { l.push(45u8); l.push(109u8); l.push(97u8); l.push(99u8); l.push(114u8); l.push(111u8); l.push(32u8); }
    proof { assert(l@ =~= o + pre_of(kind)); }
}

pub open spec fn pre_of(kind: u8) -> Seq<u8> {
    if kind == 0 { p_e9() } else if kind == 1 { p_entry() } else if kind == 2 { p_at() } else if kind == 3 { p_static() }
    else if kind == 4 { p_asm() } else if kind == 5 { p_lex() } else { p_macro() }
}

/// A line that starts with `a` does not start with `b` when they differ at an index both have.
proof fn lemma_not_starts(l: Seq<u8>, a: Seq<u8>, b: Seq<u8>, q: int)
    requires starts(l, a), 0 <= q < a.len(), q < b.len(), a[q] != b[q],
    ensures !starts(l, b),
{
    assert(l.subrange(0, a.len() as int)[q] == l[q]);
    if starts(l, b) { assert(l.subrange(0, b.len() as int)[q] == l[q]); }
}

proof fn lemma_cat_no_nl(a: Seq<u8>, b: Seq<u8>)
    requires no_nl(a), no_nl(b),
    ensures no_nl(a + b),
{
    assert forall|q: int| 0 <= q < (a + b).len() implies (a + b)[q] != 10u8 by {
        if q < a.len() { assert((a + b)[q] == a[q]); } else { assert((a + b)[q] == b[q - a.len()]); }
    }
}

/// `<pre><name> <why>\n`, informational: `why` does not end in `ok`.
fn info_line(Ghost(ds): Ghost<Seq<Dump9>>, out: &mut Vec<Vec<u8>>, kind: u8, name: &Vec<u8>, why: &[u8])
    requires lines_ok(ds, old(out)@), no_nl(name@), no_nl(why@), why@.len() >= 2,
        !(why@[why@.len() - 2] == 111u8 && why@[why@.len() - 1] == 107u8),
    ensures lines_ok(ds, final(out)@),
{
    let mut l: Vec<u8> = Vec::new();
    put_pre(&mut l, kind);
    put(&mut l, name.as_slice());
    l.push(32u8);
    put(&mut l, why);
    let ghost c = l@;
    l.push(10u8);
    proof {
        let pre = pre_of(kind);
        assert(pre.len() >= 3 && no_nl(pre));
        assert(c =~= pre + name@ + seq![32u8] + why@);
        lemma_cat_no_nl(pre, name@);
        lemma_cat_no_nl(pre + name@, seq![32u8]);
        lemma_cat_no_nl(pre + name@ + seq![32u8], why@);
        assert(l@.drop_last() =~= c);
        let n = l@.len();
        assert(l@[n - 3] == why@[why@.len() - 2]);
        assert(l@[n - 2] == why@[why@.len() - 1]);
        if ends_ok(l@) {
            assert(l@.subrange(n - 4, n as int)[1] == l@[n - 3]);
            assert(l@.subrange(n - 4, n as int)[2] == l@[n - 2]);
            assert(s_ok()[1] == 111u8 && s_ok()[2] == 107u8);
        }
        assert(!ends_ok(l@));
        assert(starts(l@, pre)) by { assert(l@.subrange(0, pre.len() as int) =~= pre); }
    }
    let ghost o = out@;
    out.push(l);
    proof {
        reveal(line9_ok);
        assert(line9_ok(ds, out@[o.len() as int]@));
        assert forall|k: int| 0 <= k < out@.len() implies line9_ok(ds, #[trigger] out@[k]@) by { if k < o.len() { assert(out@[k] == o[k]); } }
    }
}

/// `<pre><name> ok\n`.
fn ok_text(kind: u8, name: &Vec<u8>) -> (l: Vec<u8>)
    requires no_nl(name@),
    ensures l@ == pre_of(kind) + name@ + s_ok(), l@.len() > 0 && l@.last() == 10u8 && no_nl(l@.drop_last()),
        starts(l@, pre_of(kind)), ends_ok(l@),
{
    let mut l: Vec<u8> = Vec::new();
    put_pre(&mut l, kind);
    put(&mut l, name.as_slice());
    l.push(32u8); l.push(111u8); l.push(107u8); l.push(10u8);
    proof {
        let pre = pre_of(kind);
        assert(l@ =~= pre + name@ + s_ok());
        assert(l@.drop_last() =~= pre + name@ + seq![32u8, 111u8, 107u8]);
        lemma_cat_no_nl(pre, name@);
        lemma_cat_no_nl(pre + name@, seq![32u8, 111u8, 107u8]);
        assert(l@.subrange(0, pre.len() as int) =~= pre);
        assert(l@.subrange(l@.len() - 4, l@.len() as int) =~= s_ok());
    }
    l
}

/// An `e9 <name> ok` line for a root E9 holds at.
proof fn lemma_root_line(ds: Seq<Dump9>, x: nat, i: nat, o: Seq<Vec<u8>>, l: Vec<u8>)
    requires lines_ok(ds, o), e9_root(ds, x, i), l@ == root_line(ds[x as int].m.insts@[i as int].name@),
        l@.len() > 0 && l@.last() == 10u8 && no_nl(l@.drop_last()), starts(l@, p_e9()),
    ensures lines_ok(ds, o.push(l)),
{
    reveal(line9_ok);
    lemma_not_starts(l@, p_e9(), p_entry(), 2);
    assert(line9_ok(ds, l@));
    lemma_push_ok(ds, o, l);
}

/// An `e9-entry <name> ok` line for an entry that is not a stub.
proof fn lemma_entry_line(ds: Seq<Dump9>, x: nat, i: nat, o: Seq<Vec<u8>>, l: Vec<u8>)
    requires lines_ok(ds, o), e9_entry(ds, x, i), l@ == entry_line(ds[x as int].m.insts@[i as int].name@),
        l@.len() > 0 && l@.last() == 10u8 && no_nl(l@.drop_last()), starts(l@, p_entry()),
    ensures lines_ok(ds, o.push(l)),
{
    reveal(line9_ok);
    lemma_not_starts(l@, p_entry(), p_e9(), 2);
    assert(line9_ok(ds, l@));
    lemma_push_ok(ds, o, l);
}

/// E9 at a codegenned non-stub root whose walks reach only `local_ok` instances.
proof fn lemma_root_ok(ds: Seq<Dump9>, x: nat, i: nat)
    requires x < ds.len(), i < ds[x as int].m.insts@.len(), mono_row(ds[x as int].e, ds[x as int].m.insts@[i as int].id) is Some,
        !stub(ds, x, i), !ds[x as int].e.share_generics,
        forall|p: Seq<nat>| #[trigger] walk(ds, x, p) && p[0] == i ==> local_ok(ds, x, p.last()),
    ensures e9_root(ds, x, i),
{}

proof fn lemma_push_ok(ds: Seq<Dump9>, o: Seq<Vec<u8>>, l: Vec<u8>)
    requires lines_ok(ds, o), line9_ok(ds, l@),
    ensures lines_ok(ds, o.push(l)),
{
    assert forall|k: int| 0 <= k < o.push(l).len() implies line9_ok(ds, #[trigger] o.push(l)[k]@) by {
        if k < o.len() { assert(o.push(l)[k] == o[k]); }
    }
}

/// What the walks of dump `x` need: exact stub flags, complete edges, sound local verdicts.
#[verifier::opaque]
pub open spec fn roots_pre(ds: Seq<Dump9>, x: nat, succ: Seq<Vec<usize>>, stubs: Seq<bool>, bad: Seq<bool>, why: Seq<Option<&'static [u8]>>) -> bool {
    let n = ds[x as int].m.insts@.len();
    &&& x < ds.len() && succ.len() == n && stubs.len() == n && bad.len() == n && why.len() == n && n <= usize::MAX
    &&& forall|k: int| 0 <= k < n ==> stubs[k] == stub(ds, x, k as nat)
    &&& forall|j: int, t: int| 0 <= j < n && 0 <= t < succ[j]@.len() ==> #[trigger] succ[j]@[t] < n
    &&& forall|j: nat, kk: nat| j < n && kk < n && #[trigger] edge(ds, x, j, kk) ==> succ[j as int]@.contains(kk as usize)
    &&& forall|k: int| 0 <= k < n ==> bad[k] == why[k] is Some
    &&& forall|k: int| 0 <= k < n && !bad[k] ==> local_ok(ds, x, k as nat)
}

proof fn lemma_not_stub(ds: Seq<Dump9>, x: nat, succ: Seq<Vec<usize>>, stubs: Seq<bool>, bad: Seq<bool>, why: Seq<Option<&'static [u8]>>, k: int)
    requires roots_pre(ds, x, succ, stubs, bad, why), 0 <= k < stubs.len(), !stubs[k],
    ensures !stub(ds, x, k as nat),
{
    reveal(roots_pre);
}

/// A report reason: at least two bytes, no `\n`, not ending in `ok`.
fn why_ok(w: &[u8]) -> (r: bool)
    ensures r ==> no_nl(w@) && w@.len() >= 2 && !(w@[w@.len() - 2] == 111u8 && w@[w@.len() - 1] == 107u8),
{
    w.len() >= 2 && !(w[w.len() - 2] == 111u8 && w[w.len() - 1] == 107u8) && !has_nl(w)
}

proof fn lemma_stub_flag(ds: Seq<Dump9>, x: nat, succ: Seq<Vec<usize>>, stubs: Seq<bool>, bad: Seq<bool>, why: Seq<Option<&'static [u8]>>, k: int)
    requires roots_pre(ds, x, succ, stubs, bad, why), 0 <= k < stubs.len(),
    ensures stubs[k] == stub(ds, x, k as nat),
{
    reveal(roots_pre);
}

/// The lines of the root `mono[q]` of dump `x`; marks the instance that made it fail in `blamed`. `Ok(true)`: the row
/// is `row_ok`.
fn one_root(ds: &Vec<Dump9>, x: usize, q: usize, succ: &Vec<Vec<usize>>, stubs: &Vec<bool>, bad: &Vec<bool>,
    why: &Vec<Option<&'static [u8]>>, out: &mut Vec<Vec<u8>>, blamed: &mut Vec<bool>) -> (r: Result<bool, Vec<u8>>)
    requires x < ds@.len(), q < ds@[x as int].e.mono@.len(), lines_ok(ds@, old(out)@), old(blamed)@.len() == ds@[x as int].m.insts@.len(),
        roots_pre(ds@, x as nat, succ@, stubs@, bad@, why@), !ds@[x as int].e.share_generics,
        succ@.len() == ds@[x as int].m.insts@.len(), stubs@.len() == succ@.len(), why@.len() == succ@.len(),
    ensures lines_ok(ds@, final(out)@), final(blamed)@.len() == old(blamed)@.len(),
        r matches Ok(true) ==> row_ok(ds@, x as nat, q as int),
{
    let (m, e) = (&ds[x].m, &ds[x].e);
    let i = match x_inst_idx(m, e.mono[q].inst) { Some(i) => i, None => { return Err(cat(b"e9: a mono row names no dumped instance", b"")); } };
    let rq = match x_mono_row(e, m.insts[i].id) { Some(rq) => rq, None => { return Err(cat(b"e9: a mono row is not found by its instance", b"")); } };
    let name = &m.insts[i].name;
    if has_nl(name.as_slice()) { return Err(cat(b"e9: an instance name holds a newline: ", name.as_slice())); }
    proof { lemma_stub_flag(ds@, x as nat, succ@, stubs@, bad@, why@, i as int); }
    if stubs[i] {
        if e.mono[q].entry {
            if !why_ok(b"Stub") { return Err(cat(b"e9: bad reason", b"")); }
            info_line(Ghost(ds@), out, 1, name, b"Stub");
            return Ok(false);
        }
        return Ok(true);
    }
    if e.mono[rq].entry {
        let l = ok_text(1, name);
        proof { lemma_entry_line(ds@, x as nat, i as nat, out@, l); }
        out.push(l);
    }
    match bfs(Ghost(ds@), Ghost(x as nat), i, succ, stubs, bad, Ghost(why@)) {
        None => {
            let l = ok_text(0, name);
            proof {
                lemma_root_ok(ds@, x as nat, i as nat);
                lemma_root_line(ds@, x as nat, i as nat, out@, l);
            }
            out.push(l);
            Ok(true)
        },
        Some(c) => {
            let w = match why[c] { Some(w) => w, None => b"Unknown" };
            if !why_ok(w) { return Err(cat(b"e9: bad reason", b"")); }
            info_line(Ghost(ds@), out, 0, name, w);
            blamed.set(c, true);
            Ok(false)
        },
    }
}

/// The static `statics[s]` of dump `x`: a line when it fails; `Ok(true)`: `e9_static`.
fn one_static(ds: &Vec<Dump9>, x: usize, s: usize, succ: &Vec<Vec<usize>>, stubs: &Vec<bool>, bad: &Vec<bool>,
    why: &Vec<Option<&'static [u8]>>, out: &mut Vec<Vec<u8>>) -> (r: Result<bool, Vec<u8>>)
    requires x < ds@.len(), s < ds@[x as int].e.statics@.len(), lines_ok(ds@, old(out)@),
        roots_pre(ds@, x as nat, succ@, stubs@, bad@, why@), !ds@[x as int].e.share_generics,
        succ@.len() == ds@[x as int].m.insts@.len(), stubs@.len() == succ@.len(), why@.len() == succ@.len(),
    ensures lines_ok(ds@, final(out)@), r matches Ok(true) ==> e9_static(ds@, x as nat, s as nat),
{
    let (m, e) = (&ds[x].m, &ds[x].e);
    let path = &e.statics[s].path;
    if has_nl(path.as_slice()) { return Err(cat(b"e9: a static path holds a newline: ", path.as_slice())); }
    let raw = &e.statics[s].raw;
    let mut y: usize = 0;
    while y < raw.len()
        invariant y <= raw@.len(), *raw == ds@[x as int].e.statics@[s as int].raw, m == ds@[x as int].m, x < ds@.len(), no_nl(path@),
            lines_ok(ds@, out@), roots_pre(ds@, x as nat, succ@, stubs@, bad@, why@), succ@.len() == m.insts@.len(),
            stubs@.len() == succ@.len(), why@.len() == succ@.len(),
            forall|z: int| 0 <= z < y ==> (inst_idx(*m, #[trigger] raw@[z]) matches Some(k) ==> !stub(ds@, x as nat, k) && walk_ok(ds@, x as nat, k)),
        decreases raw.len() - y,
    {
        match x_inst_idx(m, raw[y]) {
            Some(k) => {
                proof { lemma_stub_flag(ds@, x as nat, succ@, stubs@, bad@, why@, k as int); }
                if stubs[k] {
                    if !why_ok(b"StubReached") { return Err(cat(b"e9: bad reason", b"")); }
                    info_line(Ghost(ds@), out, 3, path, b"StubReached");
                    return Ok(false);
                }
                match bfs(Ghost(ds@), Ghost(x as nat), k, succ, stubs, bad, Ghost(why@)) {
                    None => {},
                    Some(c) => {
                        let w = match why[c] { Some(w) => w, None => b"Unknown" };
                        if !why_ok(w) { return Err(cat(b"e9: bad reason", b"")); }
                        info_line(Ghost(ds@), out, 3, path, w);
                        return Ok(false);
                    },
                }
            },
            None => {},
        }
        y += 1;
    }
    proof {
        assert forall|k: nat| #[trigger] in_ids(*m, raw@, k) implies !stub(ds@, x as nat, k) && walk_ok(ds@, x as nat, k) by {
            let z = choose|z: int| 0 <= z < raw@.len() && inst_idx(*m, #[trigger] raw@[z]) == Some(k);
        }
    }
    Ok(true)
}

/// The lines of dump `x`'s roots, and `e9-at` lines for the instances that made a root fail.
fn dump_lines(ds: &Vec<Dump9>, x: usize, out: &mut Vec<Vec<u8>>, dsrc: &Vec<u8>) -> (r: Result<bool, Vec<u8>>)
    requires x < ds@.len(), lines_ok(ds@, old(out)@), !ds@[x as int].e.share_generics, dsrc_ok(ds@, dsrc@),
    ensures lines_ok(ds@, final(out)@),
        r matches Ok(true) ==> (forall|q: int| 0 <= q < ds@[x as int].e.mono@.len() ==> #[trigger] row_ok(ds@, x as nat, q))
            && (forall|s: int| 0 <= s < ds@[x as int].e.statics@.len() ==> #[trigger] e9_static(ds@, x as nat, s as nat))
            && ds@[x as int].e.asm@.len() == 0,
{
    let (m, e) = (&ds[x].m, &ds[x].e);
    let n = m.insts.len();
    // (A or B, C) per instance, then each reify row's closure type, then the stub flags
    let mut ab: Vec<bool> = Vec::new();
    let mut cs: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, n == ds@[x as int].m.insts@.len(), m == ds@[x as int].m, x < ds@.len(), ab@.len() == k, cs@.len() == k,
            forall|q: int| 0 <= q < k ==> ab@[q] == (stub_a(ds@, x as nat, q as nat) || stub_b(ds@, x as nat, q as nat)),
            forall|q: int| 0 <= q < k ==> cs@[q] == stub_c(ds@, x as nat, q as nat),
        decreases n - k,
    {
        let (a, c) = x_stub_abc(ds, x, k);
        ab.push(a);
        cs.push(c);
        k += 1;
    }
    let mut gct: Vec<bool> = Vec::new();
    let mut y: usize = 0;
    while y < e.reifies.len()
        invariant y <= e.reifies@.len(), e == ds@[x as int].e, x < ds@.len(), gct@.len() == y, cs@.len() == ds@[x as int].m.insts@.len(),
            forall|q: int| 0 <= q < cs@.len() ==> cs@[q] == stub_c(ds@, x as nat, q as nat),
            forall|q: int| 0 <= q < y ==> gct@[q] == ghost_closure_ty(ds@, x as nat, e.reifies@[q].fn_ty),
        decreases e.reifies.len() - y,
    {
        gct.push(x_ghost_closure_ty(ds, x, e.reifies[y].fn_ty, &cs));
        y += 1;
    }
    let mut stubs: Vec<bool> = Vec::new();
    let mut succ: Vec<Vec<usize>> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, n == ds@[x as int].m.insts@.len(), x < ds@.len(), stubs@.len() == k, succ@.len() == k,
            ab@.len() == n, cs@.len() == n, gct@.len() == ds@[x as int].e.reifies@.len(),
            forall|q: int| 0 <= q < n ==> ab@[q] == (stub_a(ds@, x as nat, q as nat) || stub_b(ds@, x as nat, q as nat)),
            forall|q: int| 0 <= q < n ==> cs@[q] == stub_c(ds@, x as nat, q as nat),
            forall|q: int| 0 <= q < gct@.len() ==> gct@[q] == ghost_closure_ty(ds@, x as nat, ds@[x as int].e.reifies@[q].fn_ty),
            forall|q: int| 0 <= q < k ==> stubs@[q] == stub(ds@, x as nat, q as nat),
            forall|j: int, t: int| 0 <= j < k && 0 <= t < succ@[j]@.len() ==> #[trigger] succ@[j]@[t] < n,
            forall|j: nat, kk: nat| j < k && kk < n && #[trigger] edge(ds@, x as nat, j, kk) ==> succ@[j as int]@.contains(kk as usize),
        decreases n - k,
    {
        stubs.push(ab[k] || cs[k] || x_stub_r(ds, x, k, &gct));
        succ.push(x_succs(ds, x, k));
        k += 1;
    }
    let mut why: Vec<Option<&'static [u8]>> = Vec::new();
    let mut bad: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, n == ds@[x as int].m.insts@.len(), x < ds@.len(), why@.len() == k, bad@.len() == k,
            stubs@.len() == n, succ@.len() == n, gct@.len() == ds@[x as int].e.reifies@.len(),
            forall|q: int| 0 <= q < gct@.len() ==> gct@[q] == ghost_closure_ty(ds@, x as nat, ds@[x as int].e.reifies@[q].fn_ty),
            forall|q: int| 0 <= q < n ==> stubs@[q] == stub(ds@, x as nat, q as nat),
            forall|j: int, t: int| 0 <= j < n && 0 <= t < succ@[j]@.len() ==> #[trigger] succ@[j]@[t] < n,
            forall|j: nat, kk: nat| j < n && kk < n && #[trigger] edge(ds@, x as nat, j, kk) ==> succ@[j as int]@.contains(kk as usize),
            forall|q: int| 0 <= q < k ==> bad@[q] == why@[q] is Some,
            forall|q: int| 0 <= q < k && !bad@[q] ==> local_ok(ds@, x as nat, q as nat), dsrc_ok(ds@, dsrc@),
        decreases n - k,
    {
        proof { assert forall|kk: nat| kk < n && edge(ds@, x as nat, k as nat, kk) implies succ@[k as int]@.contains(kk as usize) by {} }
        let w = x_local(ds, x, k, &succ[k], &stubs, &gct, dsrc);
        bad.push(w.is_some());
        why.push(w);
        k += 1;
    }
    // the roots: every codegenned instance that is not a stub
    proof { reveal(roots_pre); }
    let mut blamed: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, blamed@.len() == k,
        decreases n - k,
    {
        blamed.push(false);
        k += 1;
    }
    let mut all = true;
    let mut q: usize = 0;
    while q < e.mono.len()
        invariant q <= e.mono@.len(), e == ds@[x as int].e, n == ds@[x as int].m.insts@.len(), x < ds@.len(),
            lines_ok(ds@, out@), blamed@.len() == n, roots_pre(ds@, x as nat, succ@, stubs@, bad@, why@),
            succ@.len() == n, stubs@.len() == n, why@.len() == n, !e.share_generics,
            all ==> forall|z: int| 0 <= z < q ==> #[trigger] row_ok(ds@, x as nat, z),
        decreases e.mono.len() - q,
    {
        let ok = one_root(ds, x, q, &succ, &stubs, &bad, &why, out, &mut blamed)?;
        all = all && ok;
        q += 1;
    }
    let mut s: usize = 0;
    while s < e.statics.len()
        invariant s <= e.statics@.len(), e == ds@[x as int].e, n == ds@[x as int].m.insts@.len(), x < ds@.len(),
            lines_ok(ds@, out@), roots_pre(ds@, x as nat, succ@, stubs@, bad@, why@),
            succ@.len() == n, stubs@.len() == n, why@.len() == n, !e.share_generics,
            all ==> forall|z: int| 0 <= z < e.mono@.len() ==> #[trigger] row_ok(ds@, x as nat, z),
            all ==> forall|z: int| 0 <= z < s ==> #[trigger] e9_static(ds@, x as nat, z as nat),
        decreases e.statics.len() - s,
    {
        let ok = one_static(ds, x, s, &succ, &stubs, &bad, &why, out)?;
        all = all && ok;
        s += 1;
    }
    let mut a: usize = 0;
    while a < e.asm.len()
        invariant a <= e.asm@.len(), e == ds@[x as int].e, x < ds@.len(), lines_ok(ds@, out@),
            all ==> (forall|z: int| 0 <= z < e.mono@.len() ==> #[trigger] row_ok(ds@, x as nat, z))
                && (forall|z: int| 0 <= z < e.statics@.len() ==> #[trigger] e9_static(ds@, x as nat, z as nat)),
        decreases e.asm.len() - a,
    {
        let path = &e.asm[a].path;
        if has_nl(path.as_slice()) || !why_ok(b"Refused") { return Err(cat(b"e9: an asm path holds a newline", b"")); }
        info_line(Ghost(ds@), out, 4, path, b"Refused");
        all = false;
        a += 1;
    }
    let all = all && e.asm.len() == 0;
    // each lex row E9 refuses (every root reaching a def of this dump fails `marked` on it)
    let mut q: usize = 0;
    while q < e.lex.len()
        invariant q <= e.lex@.len(), e == ds@[x as int].e, x < ds@.len(), lines_ok(ds@, out@),
            all ==> (forall|z: int| 0 <= z < e.mono@.len() ==> #[trigger] row_ok(ds@, x as nat, z))
                && (forall|z: int| 0 <= z < e.statics@.len() ==> #[trigger] e9_static(ds@, x as nat, z as nat))
                && e.asm@.len() == 0,
        decreases e.lex.len() - q,
    {
        let l = &e.lex[q];
        if !crate::e9_lex::x_lex_row_ok(l) {
            let mut name: Vec<u8> = Vec::new();
            put(&mut name, l.file.as_slice());
            name.push(58u8);
            put(&mut name, crate::text::dec(l.off as u64).as_slice());
            name.push(32u8);
            put(&mut name, l.ident.as_slice());
            if has_nl(name.as_slice()) || !why_ok(b"Refused") { return Err(cat(b"e9: a lex row's file or ident holds a newline", b"")); }
            info_line(Ghost(ds@), out, 5, &name, b"Refused");
        }
        q += 1;
    }
    // each macro of another crate whose expansions E9 refuses (a proc macro, or no body): once per macro row
    let mut q: usize = 0;
    while q < e.macros.len()
        invariant q <= e.macros@.len(), e == ds@[x as int].e, x < ds@.len(), lines_ok(ds@, out@),
            all ==> (forall|z: int| 0 <= z < e.mono@.len() ==> #[trigger] row_ok(ds@, x as nat, z))
                && (forall|z: int| 0 <= z < e.statics@.len() ==> #[trigger] e9_static(ds@, x as nat, z as nat))
                && e.asm@.len() == 0,
        decreases e.macros.len() - q,
    {
        let r = &e.macros[q];
        let exempt = crate::json::bytes_eq(r.krate.as_slice(), m.crate_name.as_slice())
            || crate::json::bytes_eq(r.krate.as_slice(), b"verus_builtin_macros");
        if !exempt && !((r.builtin && crate::e9_lex::x_builtin_ok_pub(&r.path))
            || (!r.builtin && crate::json::bytes_eq(r.loaded.as_slice(), b"MacroDef") && r.body.is_some())) {
            let mut name: Vec<u8> = Vec::new();
            put(&mut name, r.krate.as_slice());
            name.push(32u8);
            put(&mut name, r.path.as_slice());
            if has_nl(name.as_slice()) || !why_ok(b"Refused") { return Err(cat(b"e9: a macro row's name holds a newline", b"")); }
            info_line(Ghost(ds@), out, 6, &name, b"Refused");
        }
        q += 1;
    }
    let mut c: usize = 0;
    while c < n
        invariant c <= n, n == ds@[x as int].m.insts@.len(), m == ds@[x as int].m, x < ds@.len(), lines_ok(ds@, out@),
            blamed@.len() == n, why@.len() == n, e == ds@[x as int].e,
            all ==> (forall|z: int| 0 <= z < e.mono@.len() ==> #[trigger] row_ok(ds@, x as nat, z))
                && (forall|z: int| 0 <= z < e.statics@.len() ==> #[trigger] e9_static(ds@, x as nat, z as nat))
                && e.asm@.len() == 0,
        decreases n - c,
    {
        if blamed[c] {
            let name = &m.insts[c].name;
            let w = match why[c] { Some(w) => w, None => b"Unknown" };
            if has_nl(name.as_slice()) || !why_ok(w) { return Err(cat(b"e9: bad culprit line", b"")); }
            info_line(Ghost(ds@), out, 2, name, w);
        }
        c += 1;
    }
    Ok(all)
}

// ------------------------------------------------------------------ the pipeline

pub open spec fn loaded(dumps: Seq<Vec<u8>>, js: Seq<Json>, ds: Seq<Dump9>, x: int) -> bool {
    forall|y: int| 0 <= y < x ==> #[trigger] print(js[y]) == dumps[y]@
        && (forall|j2: Json| #[trigger] print(j2) == dumps[y]@ ==> jeq(j2, js[y]))
        && decode_crate(js[y], ds[y].m) && decode_e9(js[y], ds[y].e) && !ds[y].e.share_generics
}

/// The manifest's lines are well formed, the dumps are exactly its members', and every instance's crate is a member
/// or an external (`ws_ok`); else why not.
fn x_ws_ok(ds: &Vec<Dump9>, man: &[u8]) -> (r: Result<(), Vec<u8>>)
    ensures r is Ok ==> ws_ok(ds@, man@),
{
    let ls = crate::policy::split_exec(man, 10u8);
    let ghost lv = crate::policy::split(man@, 10u8);
    let mut q: usize = 0;
    while q < ls.len()
        invariant q <= ls@.len(), views(ls@) == lv,
            forall|z: int| 0 <= z < q ==> man_line(#[trigger] lv[z]),
            forall|z: int| 0 <= z < q && starts(#[trigger] lv[z], b"member "@) ==>
                exists|y: int| 0 <= y < ds@.len() && b"member "@ + (#[trigger] ds@[y]).m.crate_name@ == lv[z],
        decreases ls.len() - q,
    {
        proof { assert(views(ls@)[q as int] == ls@[q as int]@); }
        let l = &ls[q];
        let mem = crate::policy::starts_pub(l, b"member ");
        let dir = crate::policy::starts_pub(l, b"member-dir ") && l.len() > 0 && l[l.len() - 1] == 47u8;
        if !(l.len() == 0 || l[0] == 35u8 || mem || crate::policy::starts_pub(l, b"external ") || dir || crate::policy::starts_pub(l, b"verus-args ")) {
            return Err(cat(b"e9: a manifest line is not `member`, `external`, `member-dir <dir>/`, `verus-args`, `#` or blank: ", l.as_slice()));
        }
        if mem {
            let mut y: usize = 0;
            let mut found = false;
            while y < ds.len() && !found
                invariant y <= ds@.len(), found ==> exists|w: int| 0 <= w < ds@.len() && b"member "@ + (#[trigger] ds@[w]).m.crate_name@ == l@,
                decreases ds.len() - y,
            {
                let t = cat2(b"member ", ds[y].m.crate_name.as_slice());
                if crate::json::bytes_eq(t.as_slice(), l.as_slice()) {
                    proof { assert(b"member "@ + ds@[y as int].m.crate_name@ == l@); }
                    found = true;
                }
                y += 1;
            }
            if !found { return Err(cat(b"e9: a member has no dump: ", l.as_slice())); }
        }
        q += 1;
    }
    let mut x: usize = 0;
    while x < ds.len()
        invariant x <= ds@.len(), views(ls@) == lv,
            forall|z: int| 0 <= z < lv.len() ==> man_line(#[trigger] lv[z]),
            forall|z: int| 0 <= z < lv.len() && starts(#[trigger] lv[z], b"member "@) ==>
                exists|y: int| 0 <= y < ds@.len() && b"member "@ + (#[trigger] ds@[y]).m.crate_name@ == lv[z],
            forall|y: int| 0 <= y < x ==> is_member(lv, (#[trigger] ds@[y]).m.crate_name@),
            forall|y: int, i: int| 0 <= y < x && 0 <= i < ds@[y].m.insts@.len() ==>
                is_member(lv, (#[trigger] ds@[y].m.insts@[i]).krate@) || is_external(lv, ds@[y].m.insts@[i].krate@),
            forall|y: int, i: int| 0 <= y < x && 0 <= i < ds@[y].e.crates@.len() ==> src_ok(lv, #[trigger] ds@[y].e.crates@[i]),
        decreases ds.len() - x,
    {
        let mut c: usize = 0;
        while c < ds[x].e.crates.len()
            invariant x < ds@.len(), c <= ds@[x as int].e.crates@.len(), views(ls@) == lv,
                forall|w: int| 0 <= w < c ==> src_ok(lv, #[trigger] ds@[x as int].e.crates@[w]),
            decreases ds@[x as int].e.crates@.len() - c,
        {
            if !x_marker_src_ok(&ds[x].e.crates[c]) {
                return Err(cat(b"e9: the budget marker's crate byteq is not crates/byteq: ", ds[x].e.crates[c].src.as_slice()));
            }
            if !x_src_ok(&ls, &ds[x].e.crates[c]) {
                return Err(cat(b"e9: a crate is neither a member nor an external, or an external's source is not absolute or is under a member-dir: ", ds[x].e.crates[c].name.as_slice()));
            }
            c += 1;
        }
        if !x_listed(&ls, b"member ", &ds[x].m.crate_name) { return Err(cat(b"e9: a dump's crate is not a member: ", ds[x].m.crate_name.as_slice())); }
        let mut i: usize = 0;
        while i < ds[x].m.insts.len()
            invariant x < ds@.len(), i <= ds@[x as int].m.insts@.len(), views(ls@) == lv,
                forall|w: int| 0 <= w < i ==> is_member(lv, (#[trigger] ds@[x as int].m.insts@[w]).krate@)
                    || is_external(lv, ds@[x as int].m.insts@[w].krate@),
            decreases ds@[x as int].m.insts@.len() - i,
        {
            let k = &ds[x].m.insts[i].krate;
            if !(x_listed(&ls, b"member ", k) || x_listed(&ls, b"external ", k)) {
                return Err(cat(b"e9: a crate is neither a member nor an external: ", k.as_slice()));
            }
            i += 1;
        }
        x += 1;
    }
    crate::e9_feat::x_feats_ok(ds, &ls)?;
    Ok(())
}

fn cat2(a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    ensures r@ == a@ + b@,
{
    let mut r: Vec<u8> = Vec::new();
    put(&mut r, a);
    put(&mut r, b);
    proof { assert(r@ =~= a@ + b@); }
    r
}

/// `views(ls)` holds `p + k`.
fn x_listed(ls: &Vec<Vec<u8>>, p: &[u8], k: &Vec<u8>) -> (r: bool)
    ensures r == views(ls@).contains(p@ + k@),
{
    let t = cat2(p, k.as_slice());
    let mut q: usize = 0;
    while q < ls.len()
        invariant q <= ls@.len(), t@ == p@ + k@, forall|z: int| 0 <= z < q ==> views(ls@)[z] != p@ + k@,
        decreases ls.len() - q,
    {
        proof { assert(views(ls@)[q as int] == ls@[q as int]@); }
        if crate::json::bytes_eq(ls[q].as_slice(), t.as_slice()) {
            proof { assert(views(ls@)[q as int] == p@ + k@); }
            return true;
        }
        q += 1;
    }
    proof {
        if views(ls@).contains(p@ + k@) {
            let z = choose|z: int| 0 <= z < views(ls@).len() && views(ls@)[z] == p@ + k@;
            assert(views(ls@).len() == ls@.len());
        }
    }
    false
}

/// `marker_src_ok` for one crate row.
fn x_marker_src_ok(c: &CrateRow) -> (r: bool)
    ensures r == marker_src_ok(*c),
{
    !bytes_eq(c.name.as_slice(), b"byteq") || bytes_eq(c.src.as_slice(), b"crates/byteq/src/lib.rs")
}

/// `src_ok` for one crate row.
fn x_src_ok(ls: &Vec<Vec<u8>>, c: &CrateRow) -> (r: bool)
    ensures r ==> src_ok(views(ls@), *c),
{
    if !x_marker_src_ok(c) { return false; }
    let ext = x_listed(ls, b"external ", &c.name);
    if !ext { return x_listed(ls, b"member ", &c.name); }
    if !x_listed(ls, b"member ", &c.name) && !ext { return false; }
    if c.src.len() == 0 || c.src[0] != 47u8 { return false; }
    let mut q: usize = 0;
    while q < ls.len()
        invariant q <= ls@.len(),
            forall|z: int| 0 <= z < q && starts(#[trigger] views(ls@)[z], b"member-dir "@) ==> !starts(c.src@, dir_of(views(ls@)[z])),
        decreases ls.len() - q,
    {
        proof { assert(views(ls@)[q as int] == ls@[q as int]@); }
        let l = &ls[q];
        if crate::policy::starts_pub(l, b"member-dir ") {
            let d = crate::e9_lex::x_sub_pub(l, 11, l.len());
            if crate::policy::starts_pub(&c.src, d.as_slice()) { return false; }
        }
        q += 1;
    }
    proof { assert(views(ls@).len() == ls@.len()); }
    true
}

/// **E9's pipeline.** The dumps' bytes (one per crate compilation of the shipped build) and the manifest's in; the
/// report's bytes and whether E9 holds for every codegenned instance and static of every dump out, or why there is no
/// report (a malformed dump or manifest, a member with no dump, a crate on neither list, `share_generics`). Lines come
/// per dump, in `mono` order.
pub fn e9_pipeline(dumps: &Vec<Vec<u8>>, man: &[u8]) -> (r: Result<(Vec<u8>, bool), Vec<u8>>)
    ensures r matches Ok((out, all)) ==> e9_report_sound(views(dumps@), man@, out@, all),
{
    let mut ds: Vec<Dump9> = Vec::new();
    let ghost mut js: Seq<Json> = Seq::empty();
    let mut x: usize = 0;
    while x < dumps.len()
        invariant x <= dumps@.len(), ds@.len() == x, js.len() == x, loaded(dumps@, js, ds@, x as int),
        decreases dumps.len() - x,
    {
        let j = match parse(dumps[x].as_slice()) { Some(j) => j, None => { return Err(cat(b"e9: a dump is not JSON in the dump's subset", b"")); } };
        let ghost jj = j;
        let (m, o) = match decode_parts(j) { Some(p) => p, None => { return Err(cat(b"e9: a dump does not decode as a MIR crate", b"")); } };
        let e = match dec_e9(Ghost(jj), o) { Some(e) => e, None => { return Err(cat(b"e9: a dump's e9 record does not decode", b"")); } };
        if e.share_generics { return Err(cat(b"e9: a dump was compiled with share_generics: ", m.crate_name.as_slice())); }
        proof {
            assert forall|j2: Json| #[trigger] print(j2) == dumps@[x as int]@ implies jeq(j2, jj) by {
                crate::json_inj::theorem_print_injective(j2, jj);
            }
        }
        let ghost d0 = ds@;
        ds.push(Dump9 { m, e });
        proof {
            let j0 = js;
            js = js.push(jj);
            assert forall|y: int| 0 <= y < x + 1 implies #[trigger] print(js[y]) == dumps@[y]@
                && (forall|j2: Json| #[trigger] print(j2) == dumps@[y]@ ==> jeq(j2, js[y]))
                && decode_crate(js[y], ds@[y].m) && decode_e9(js[y], ds@[y].e) && !ds@[y].e.share_generics by {
                if y < x { assert(js[y] == j0[y]); assert(ds@[y] == d0[y]); }
            }
            assert(loaded(dumps@, js, ds@, x as int + 1));
        }
        x += 1;
    }
    x_ws_ok(&ds, man)?;
    let dsrc = x_dsrc(&ds);
    let mut lines: Vec<Vec<u8>> = Vec::new();
    let mut all = true;
    let mut x: usize = 0;
    while x < ds.len()
        invariant x <= ds@.len(), lines_ok(ds@, lines@), loaded(dumps@, js, ds@, ds@.len() as int), ds@.len() == dumps@.len(),
            js.len() == dumps@.len(), ws_ok(ds@, man@), dsrc_ok(ds@, dsrc@),
            all ==> forall|y: int| 0 <= y < x ==> {
                &&& forall|q: int| 0 <= q < ds@[y].e.mono@.len() ==> #[trigger] row_ok(ds@, y as nat, q)
                &&& forall|s: int| 0 <= s < ds@[y].e.statics@.len() ==> #[trigger] e9_static(ds@, y as nat, s as nat)
                &&& ds@[y].e.asm@.len() == 0
            },
        decreases ds.len() - x,
    {
        proof { assert(print(js[x as int]) == dumps@[x as int]@ ==> !ds@[x as int].e.share_generics); }
        let ok = dump_lines(&ds, x, &mut lines, &dsrc)?;
        all = all && ok;
        x += 1;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < lines.len()
        invariant k <= lines@.len(), out@ == views(lines@).subrange(0, k as int).flatten_alt(),
            loaded(dumps@, js, ds@, ds@.len() as int), ds@.len() == dumps@.len(), js.len() == dumps@.len(), lines_ok(ds@, lines@),
            ws_ok(ds@, man@), all ==> e9_complete(ds@),
        decreases lines.len() - k,
    {
        put(&mut out, lines[k].as_slice());
        k += 1;
        proof { assert(views(lines@).subrange(0, k as int).drop_last() =~= views(lines@).subrange(0, k - 1)); }
    }
    proof {
        let ls = views(lines@);
        assert(ls.subrange(0, lines@.len() as int) =~= ls);
        ls.lemma_flatten_and_flatten_alt_are_equivalent();
        assert forall|q: int| 0 <= q < ls.len() implies line9_ok(ds@, #[trigger] ls[q]) by { assert(ls[q] == lines@[q]@); }
        assert(views(dumps@).len() == dumps@.len());
        assert forall|y: int| 0 <= y < views(dumps@).len() implies #[trigger] print(js[y]) == views(dumps@)[y]
            && (forall|j2: Json| #[trigger] print(j2) == views(dumps@)[y] ==> jeq(j2, js[y]))
            && decode_crate(js[y], ds@[y].m) && decode_e9(js[y], ds@[y].e) by {
            assert(views(dumps@)[y] == dumps@[y]@);
        }
        assert(decodes(views(dumps@), js, ds@));
        assert(e9_holds(ds@, man@, out@, all));
        crate::e9_cong_run::lemma_every_decoding(views(dumps@), js, ds@, man@, out@, all);
        assert(e9_report_sound(views(dumps@), man@, out@, all));
    }
    Ok((out, all))
}

} // verus!
