//! No library work goes unpaid (RCA 2026-12-22-flat-ticks): `paid_loops` answers for the workspace's own fns, this for
//! what they run of the standard library, and for the drops. A budgeted body runs no library fn or drop glue that loops,
//! recurses, copies a run of elements or calls what the dump has no body of, itself or through a fn without the Budget,
//! unless the policy names the pair (`counted <fn> <library fn>`) or the library fn (`counted <library fn>`: a fixed number
//! of steps), each with its reason. No line excuses drop glue: a value that owns many is taken apart on the Budget, or shown
//! empty (`byteq::drops`); a line would outlive its reason (RCA 2026-12-22-owned-slots-leak). A call that does not return ends the run and is not followed. The rule reads the bodies' graphs alone.
#[allow(unused_imports)]
use crate::budget_cover::*;
use crate::json::bytes_eq;
#[allow(unused_imports)]
use crate::lower_fn::*;
use crate::mir::*;
use crate::paid_loops::*;
use crate::policy::*;
#[allow(unused_imports)]
use crate::sem::*;
use vstd::prelude::*;

verus! {

pub open spec fn glue_name() -> Seq<u8> { b"std::ptr::drop_glue"@ }

pub open spec fn is_glue(m: MirCrate, j: int) -> bool { m.insts@[j].key@ == glue_name() }

/// The type of the place a `Drop` names: `place_ty`, or, in the glue of a `Box`, what its raw pointer points to (`sem`
/// gives such a place no type).
pub open spec fn drop_ty(m: MirCrate, b: Body, p: Place) -> Option<Ty> {
    if p.local < b.locals@.len() && p.projection@.len() == 1 && p.projection@[0] is Deref {
        match rigid(m, b.locals@[p.local as int].ty) { Some(RigidTy::RawPtr(t, _)) => Some(t), _ => place_ty(m, b, p) }
    } else { place_ty(m, b, p) }
}

fn drop_ty_x(m: &MirCrate, b: &Body, p: &Place) -> (r: Option<Ty>)
    ensures r == drop_ty(*m, *b, *p),
{
    if p.local < b.locals.len() && p.projection.len() == 1 {
        if let ProjectionElem::Deref = &p.projection[0] {
            if let Some(RigidTy::RawPtr(t, _)) = crate::look::x_rigid(m, b.locals[p.local].ty) { return Some(*t); }
        }
    }
    crate::lower::x_place_ty(m, b, p)
}

/// The instance block `x` of `b` runs: the fn it calls, or the glue of the value it drops.
pub open spec fn runs(m: MirCrate, b: Body, x: int) -> Option<int> {
    match b.blocks@[x].terminator.kind {
        TerminatorKind::Drop { place, .. } => match drop_ty(m, b, place) {
            Some(t) => match drop_row(m, t) {
                Some(d) => if d.empty { None } else { match inst_idx(m, d.glue) { Some(j) => Some(j as int), None => None } },
                None => None,
            },
            None => None,
        },
        TerminatorKind::Call { target, .. } => if target is Some { callee(m, b, x) } else { None },
        _ => None,
    }
}

/// Block `x` of `b` calls or drops something the dump does not name.
pub open spec fn lost(m: MirCrate, b: Body, x: int) -> bool {
    match b.blocks@[x].terminator.kind {
        TerminatorKind::Drop { place, .. } => runs(m, b, x) is None
            && !(drop_ty(m, b, place) matches Some(t) && drop_row(m, t) matches Some(d) && d.empty),
        TerminatorKind::Call { target, .. } => target is Some && runs(m, b, x) is None,
        _ => false,
    }
}

/// A run of `b` may come to block `x` (a panic aborts the run, so the blocks of an unwinding are not its own).
pub open spec fn reached(b: Body, x: int) -> bool { exists|p: Seq<int>| #[trigger] path(b, p) && p[0] == 0 && p.last() == x }

/// Block `x` of `b` copies a run of elements in one statement.
pub open spec fn bulk(b: Body, x: int) -> bool {
    exists|q: int| 0 <= q < b.blocks@[x].statements@.len()
        && !((#[trigger] b.blocks@[x].statements@[q]).kind matches StatementKind::Intrinsic(k) ==> k is Assume)
}

/// Instance `j` answers for its own steps: it takes the Budget, or its line in the policy says what it does.
pub open spec fn stops(m: MirCrate, pol: Policy, j: int) -> bool {
    has(pol.counted@, m.insts@[j].key@) || !lib_crate(m.insts@[j].krate@) && answered(m, pol, j)
}

/// Drop glue or a library fn.
pub open spec fn is_std(m: MirCrate, j: int) -> bool { is_glue(m, j) || lib_crate(m.insts@[j].krate@) }

/// What a report calls instance `i` running instance `j`, and a policy line: `i`'s path, then the glue's name (its type) or
/// the fn's path.
pub open spec fn drop_line(m: MirCrate, i: int, j: int) -> Seq<u8> {
    m.insts@[i].key@ + b" "@ + if is_glue(m, j) { m.insts@[j].name@ } else { m.insts@[j].key@ }
}

/// A line answers for instance `i` running the fn `j`: it names the pair.
pub open spec fn named(m: MirCrate, pol: Policy, i: int, j: int) -> bool {
    !is_glue(m, j) && has(pol.counted@, drop_line(m, i, j))
}

/// Instance `i`, that does not answer for its own drops, runs instance `j`, and no line names the pair.
pub open spec fn link(m: MirCrate, pol: Policy, i: int, j: int) -> bool {
    &&& 0 <= i < m.insts@.len() && 0 <= j < m.insts@.len() && !stops(m, pol, i) && !named(m, pol, i, j)
    &&& m.insts@[i].body matches Some(b) && exists|x: int| 0 <= x < b.blocks@.len() && reached(b, x) && #[trigger] runs(m, b, x) == Some(j)
}

/// Instances that run each other in turn.
pub open spec fn way(m: MirCrate, pol: Policy, p: Seq<int>) -> bool {
    &&& p.len() > 0 && 0 <= p[0] < m.insts@.len()
    &&& forall|k: int| 0 <= k < p.len() - 1 ==> link(m, pol, #[trigger] p[k], p[k + 1])
}

/// Instance `i` makes a fixed number of steps itself: of the library, a body the dump has, without a loop or a bulk copy,
/// that names all it runs; any other fn answers for itself or is `fixed_n`.
pub open spec fn calm(m: MirCrate, pol: Policy, i: int) -> bool {
    if stops(m, pol, i) { true }
    else if is_std(m, i) {
        &&& m.insts@[i].kind is Item || m.insts@[i].kind is Shim
        &&& m.insts@[i].body matches Some(b) && (forall|p: Seq<int>| !#[trigger] cycle(b, p))
            && forall|x: int| 0 <= x < b.blocks@.len() && reached(b, x) ==> !#[trigger] lost(m, b, x) && !bulk(b, x)
    } else { exists|n: nat| #[trigger] fixed_n(m, pol, i, n) }
}

/// Running instance `j` makes a number of steps its code fixes: no library fn it reaches loops, copies in bulk or comes
/// round to itself.
pub open spec fn light(m: MirCrate, pol: Policy, j: int) -> bool {
    forall|p: Seq<int>| #[trigger] way(m, pol, p) && p[0] == j ==> calm(m, pol, p.last())
        && !(is_std(m, p.last()) && exists|k: int| 0 <= k < p.len() - 1 && #[trigger] p[k] == p.last())
}

pub open spec fn block_frees(m: MirCrate, pol: Policy, i: int, b: Body, x: int) -> bool {
    &&& b.blocks@[x].terminator.kind is Drop ==> !lost(m, b, x)
    &&& runs(m, b, x) matches Some(j) ==> stops(m, pol, j) || light(m, pol, j) || named(m, pol, i, j)
}

pub open spec fn body_frees(m: MirCrate, pol: Policy, i: int, b: Body) -> bool {
    forall|x: int| 0 <= x < b.blocks@.len() && reached(b, x) ==> #[trigger] block_frees(m, pol, i, b, x)
}

/// **Freed where paid**: each drop of a budgeted body, its own or of what it runs without the Budget, frees a fixed number
/// of blocks.
pub open spec fn drops_paid(m: MirCrate, pol: Policy) -> bool {
    forall|i: int| 0 <= i < m.insts@.len() && #[trigger] budget_inst(m, i) ==> body_frees(m, pol, i, m.insts@[i].body->Some_0)
}

// ------------------------------------------------------------------ the tables

/// Per block: whether it is `lost`, and what it `runs` that no line names.
type Runs = Vec<(bool, Option<usize>)>;

spec fn run_at(m: MirCrate, pol: Policy, i: int, b: Body, x: int, c: (bool, Option<usize>)) -> bool {
    reached(b, x) ==> c.0 == lost(m, b, x) && match c.1 {
        Some(j) => runs(m, b, x) == Some(j as int),
        None => runs(m, b, x) matches Some(j) ==> 0 <= j < m.insts@.len() && named(m, pol, i, j),
    }
}

spec fn runs_ok(m: MirCrate, pol: Policy, i: int, b: Body, c: Seq<(bool, Option<usize>)>) -> bool {
    c.len() == b.blocks@.len() && forall|x: int| 0 <= x < c.len() ==> run_at(m, pol, i, b, x, #[trigger] c[x])
}

spec fn rrow_ok(m: MirCrate, pol: Policy, i: int, c: Runs) -> bool { m.insts@[i].body matches Some(b) ==> runs_ok(m, pol, i, b, c@) }

spec fn rtable_ok(m: MirCrate, pol: Policy, t: Seq<Runs>) -> bool {
    t.len() == m.insts@.len() && forall|i: int| 0 <= i < t.len() ==> rrow_ok(m, pol, i, #[trigger] t[i])
}

fn line(m: &MirCrate, i: usize, j: usize) -> (r: Vec<u8>)
    requires i < m.insts@.len(), j < m.insts@.len(),
    ensures r@ == drop_line(*m, i as int, j as int),
{
    let mut r: Vec<u8> = Vec::new();
    crate::text::put(&mut r, m.insts[i].key.as_slice());
    crate::text::put(&mut r, b" ");
    if bytes_eq(m.insts[j].key.as_slice(), b"std::ptr::drop_glue") {
        crate::text::put(&mut r, m.insts[j].name.as_slice());
    } else {
        crate::text::put(&mut r, m.insts[j].key.as_slice());
    }
    proof { assert(r@ =~= drop_line(*m, i as int, j as int)); }
    r
}

/// Some line of `v` may name instance `i` first (`false`: none looks like it; a shortcut, no claim).
fn may_name(m: &MirCrate, v: &Vec<Vec<u8>>, i: usize) -> bool
    requires i < m.insts@.len(),
{
    let k = &m.insts[i].key;
    let mut q: usize = 0;
    while q < v.len()
        invariant i < m.insts@.len(),
        decreases v.len() - q,
    {
        let d = &v[q];
        if d.len() > k.len() && d[k.len()] == 32u8 {
            let mut z: usize = 0;
            while z < k.len() && d[z] == k[z]
                invariant z <= k@.len(), d@.len() > k@.len(),
                decreases k.len() - z,
            { z += 1; }
            if z == k.len() { return true; }
        }
        q += 1;
    }
    false
}

fn block_run(m: &MirCrate, b: &Body, x: usize) -> (c: (bool, Option<usize>))
    requires x < b.blocks@.len(),
    ensures c.0 == lost(*m, *b, x as int), runs(*m, *b, x as int) == match c.1 { Some(j) => Some(j as int), None => None::<int> },
{
    match &b.blocks[x].terminator.kind {
        TerminatorKind::Drop { place, .. } => {
            let t = match drop_ty_x(m, b, place) { Some(t) => t, None => return (true, None) };
            match crate::look::x_drop_row(m, t) {
                Some(d) => {
                    if d.empty { return (false, None); }
                    match crate::look::x_inst_idx(m, d.glue) { Some(j) => (false, Some(j)), None => (true, None) }
                },
                None => (true, None),
            }
        },
        TerminatorKind::Call { func, target, .. } => if target.is_none() { (false, None) } else {
            match crate::look::x_callee_of(m, func) {
                Some((j, _)) => (false, Some(j)),
                None => (true, None),
            }
        },
        _ => (false, None),
    }
}

/// Each block `x` jumps to is in `s`.
spec fn goes_in(b: Body, s: Seq<bool>, x: int) -> bool {
    forall|q: int| 0 <= q < succ_seq(b.blocks@[x].terminator.kind).len() && (#[trigger] succ_seq(b.blocks@[x].terminator.kind)[q]) < s.len()
        ==> s[succ_seq(b.blocks@[x].terminator.kind)[q] as int]
}

/// `s` holds the entry and every block a block of it jumps to.
spec fn closed(b: Body, s: Seq<bool>) -> bool {
    &&& s.len() == b.blocks@.len() && s.len() > 0 && s[0]
    &&& forall|x: int| 0 <= x < s.len() && #[trigger] s[x] ==> goes_in(b, s, x)
}

proof fn lemma_closed(b: Body, s: Seq<bool>, p: Seq<int>, k: int)
    requires closed(b, s), path(b, p), p[0] == 0, 0 <= k < p.len(),
    ensures 0 <= p[k] < s.len(), s[p[k]],
    decreases k,
{
    if k > 0 {
        lemma_closed(b, s, p, k - 1);
        assert(edge(b, p[k - 1], p[k - 1 + 1]));
        assert(goes_in(b, s, p[k - 1]));
    }
}

fn body_runs(m: &MirCrate, pol: &Policy, i: usize, b: &Body) -> (c: Runs)
    requires i < m.insts@.len(),
    ensures runs_ok(*m, *pol, i as int, *b, c@),
{
    hide(runs); hide(lost); hide(reached); hide(named);
    let may = may_name(m, &pol.counted, i);
    let s = entered(b);
    let all = !closed_x(b, &s);
    let mut c: Runs = Vec::new();
    let mut x: usize = 0;
    while x < b.blocks.len()
        invariant i < m.insts@.len(), x <= b.blocks@.len(), c@.len() == x, !all ==> closed(*b, s@), forall|q: int| 0 <= q < x ==> run_at(*m, *pol, i as int, *b, q, #[trigger] c@[q]),
        decreases b.blocks.len() - x,
    {
        let go = all || s[x];
        proof { if !go && reached(*b, x as int) { reveal(reached); let p = choose|p: Seq<int>| #[trigger] path(*b, p) && p[0] == 0 && p.last() == x; lemma_closed(*b, s@, p, p.len() - 1); } }
        let mut v = if go { block_run(m, b, x) } else { (false, None) };
        if may {
            if let Some(j) = v.1 {
                if j < m.insts.len() {
                    let l = line(m, i, j);
                    if !bytes_eq(m.insts[j].key.as_slice(), b"std::ptr::drop_glue") && has_exec(&pol.counted, l.as_slice()) { v.1 = None; proof { reveal(named); } }
                }
            }
        }
        c.push(v);
        x += 1;
    }
    c
}

/// The blocks jumps from the entry come to (unproved: `closed_x` checks it).
fn entered(b: &Body) -> (s: Vec<bool>) {
    let n = b.blocks.len();
    let mut s: Vec<bool> = Vec::new();
    let mut x: usize = 0;
    while x < n
        invariant s@.len() == x, x <= n,
        decreases n - x,
    { s.push(x == 0); x += 1; }
    let mut fuel: usize = n;
    let mut more = true;
    while more && fuel > 0
        invariant s@.len() == n, n == b.blocks@.len(),
        decreases fuel,
    {
        more = false;
        fuel -= 1;
        let mut x: usize = 0;
        while x < n
            invariant s@.len() == n, n == b.blocks@.len(),
            decreases n - x,
        {
            if s[x] {
                let v = succs(&b.blocks[x].terminator.kind);
                let mut q: usize = 0;
                while q < v.len()
                    invariant s@.len() == n,
                    decreases v.len() - q,
                {
                    if v[q] < n && !s[v[q]] { s.set(v[q], true); more = true; }
                    q += 1;
                }
            }
            x += 1;
        }
    }
    s
}

fn closed_x(b: &Body, s: &Vec<bool>) -> (r: bool)
    ensures r ==> closed(*b, s@),
{
    if s.len() != b.blocks.len() || s.len() == 0 || !s[0] { return false; }
    let mut x: usize = 0;
    while x < s.len()
        invariant x <= s@.len(), s@.len() == b.blocks@.len(), forall|q: int| 0 <= q < x && #[trigger] s@[q] ==> goes_in(*b, s@, q),
        decreases s.len() - x,
    {
        if s[x] {
            let v = succs(&b.blocks[x].terminator.kind);
            let mut q: usize = 0;
            while q < v.len()
                invariant q <= v@.len(), forall|z: int| 0 <= z < q && (#[trigger] v@[z]) < s@.len() ==> s@[v@[z] as int],
                decreases v.len() - q,
            {
                if v[q] < s.len() && !s[v[q]] { return false; }
                q += 1;
            }
        }
        x += 1;
    }
    true
}

fn run_table(m: &MirCrate, pol: &Policy) -> (t: Vec<Runs>)
    ensures rtable_ok(*m, *pol, t@),
{
    let mut t: Vec<Runs> = Vec::new();
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant i <= m.insts@.len(), t@.len() == i, forall|q: int| 0 <= q < i ==> rrow_ok(*m, *pol, q, #[trigger] t@[q]),
        decreases m.insts.len() - i,
    {
        let c = match &m.insts[i].body { Some(b) => body_runs(m, pol, i, b), None => Vec::new() };
        t.push(c);
        i += 1;
    }
    t
}

fn bulk_x(b: &Body, x: usize) -> (r: bool)
    requires x < b.blocks@.len(),
    ensures r == bulk(*b, x as int),
{
    let v = &b.blocks[x].statements;
    let mut q: usize = 0;
    while q < v.len()
        invariant v@ == b.blocks@[x as int].statements@, forall|z: int| 0 <= z < q ==> ((#[trigger] v@[z]).kind matches StatementKind::Intrinsic(k) ==> k is Assume),
        decreases v.len() - q,
    {
        if let StatementKind::Intrinsic(k) = &v[q].kind { if !matches!(k, NonDivergingIntrinsic::Assume(_)) { return true; } }
        q += 1;
    }
    false
}

/// No block of `b` is lost, or copies in bulk.
#[allow(unused_variables)] // `m` is the proof's
fn all_plain(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(i): Ghost<int>, b: &Body, c: &Runs) -> (r: bool)
    requires runs_ok(*m, pol, i, *b, c@),
    ensures r ==> forall|x: int| 0 <= x < b.blocks@.len() && reached(*b, x) ==> !#[trigger] lost(*m, *b, x) && !bulk(*b, x),
{
    hide(bulk); hide(reached); hide(lost); hide(runs); hide(named);
    let mut x: usize = 0;
    while x < c.len()
        invariant x <= c@.len(), runs_ok(*m, pol, i, *b, c@),
            forall|q: int| 0 <= q < x && reached(*b, q) ==> !#[trigger] lost(*m, *b, q) && !bulk(*b, q),
        decreases c.len() - x,
    {
        proof { assert(run_at(*m, pol, i, *b, x as int, c@[x as int])); }
        let bk = bulk_x(b, x);
        if c[x].0 || bk { return false; }
        proof {
            assert forall|q: int| 0 <= q < x + 1 && reached(*b, q) implies !#[trigger] lost(*m, *b, q) && !bulk(*b, q) by {
                if q == x { assert(c@[q].0 == lost(*m, *b, q)); }
            }
        }
        x += 1;
    }
    true
}

/// Whether instance `i` stops, whether it is the library's, whether it is calm.
fn kind(m: &MirCrate, pol: &Policy, i: usize, a: bool, f: bool, c: &Runs) -> (r: (bool, bool, bool))
    requires i < m.insts@.len(), rrow_ok(*m, *pol, i as int, *c), a ==> answered(*m, *pol, i as int), f ==> exists|n: nat| #[trigger] fixed_n(*m, *pol, i as int, n),
    ensures r.0 ==> stops(*m, *pol, i as int), r.1 == is_std(*m, i as int), r.2 ==> calm(*m, *pol, i as int),
{
    let lib = crate::budget_cover::is_lib(&m.insts[i].krate);
    let g = bytes_eq(m.insts[i].key.as_slice(), b"std::ptr::drop_glue") || lib;
    if (a && !lib) || has_exec(&pol.counted, m.insts[i].key.as_slice()) { return (true, g, true); }
    let k = if g {
        matches!(m.insts[i].kind, InstanceKind::Item | InstanceKind::Shim) && match &m.insts[i].body {
            Some(b) => loopless(b) && all_plain(m, Ghost(*pol), Ghost(i as int), b, c),
            None => false,
        }
    } else { f };
    (false, g, k)
}

// ------------------------------------------------------------------ the certificate: found unproved, then checked

/// `v[i] > 0`: instance `i` is light; what it runs is no higher, and lower when it is the library's.
spec fn cert(m: MirCrate, pol: Policy, v: Seq<usize>) -> bool {
    v.len() == m.insts@.len() && forall|i: int| 0 <= i < v.len() && #[trigger] v[i] > 0 ==> cert_at(m, pol, v, i)
}

spec fn cert_at(m: MirCrate, pol: Policy, v: Seq<usize>, i: int) -> bool {
    calm(m, pol, i) && forall|j: int| #[trigger] link(m, pol, i, j) ==> 0 < v[j] <= v[i] && (is_std(m, i) ==> v[j] < v[i])
}

proof fn lemma_way(m: MirCrate, pol: Policy, v: Seq<usize>, p: Seq<int>)
    requires cert(m, pol, v), way(m, pol, p), v[p[0]] > 0,
    ensures
        0 <= p.last() < v.len(), 0 < v[p.last()] <= v[p[0]], p.len() > 1 && is_std(m, p[0]) ==> v[p.last()] < v[p[0]],
    decreases p.len(),
{
    hide(calm); hide(is_std);
    if p.len() > 1 {
        let q = p.subrange(1, p.len() as int);
        assert(p[0int] == p[0] && link(m, pol, p[0int], p[0int + 1]));
        assert(cert_at(m, pol, v, p[0]));
        assert forall|k: int| 0 <= k < q.len() - 1 implies link(m, pol, #[trigger] q[k], q[k + 1]) by { assert(link(m, pol, p[k + 1], p[k + 1 + 1])); }
        lemma_way(m, pol, v, q);
        assert(q.last() == p.last());
    }
}

proof fn lemma_light(m: MirCrate, pol: Policy, v: Seq<usize>, j: int)
    requires cert(m, pol, v), 0 <= j < v.len(), v[j] > 0,
    ensures light(m, pol, j),
{
    hide(calm); hide(is_std); hide(link);
    assert forall|p: Seq<int>| #[trigger] way(m, pol, p) && p[0] == j implies calm(m, pol, p.last())
        && !(is_std(m, p.last()) && exists|k: int| 0 <= k < p.len() - 1 && #[trigger] p[k] == p.last()) by {
        lemma_way(m, pol, v, p);
        assert(cert_at(m, pol, v, p.last()));
        if is_std(m, p.last()) && exists|k: int| 0 <= k < p.len() - 1 && #[trigger] p[k] == p.last() {
            let k = choose|k: int| 0 <= k < p.len() - 1 && #[trigger] p[k] == p.last();
            let q = p.subrange(k, p.len() as int);
            assert(link(m, pol, p[k], p[k + 1]));
            assert(0 <= q[0] < m.insts@.len()) by { reveal(link); }
            assert forall|h: int| 0 <= h < q.len() - 1 implies link(m, pol, #[trigger] q[h], q[h + 1]) by { assert(link(m, pol, p[k + h], p[k + h + 1])); }
            lemma_way(m, pol, v, q);
        }
    }
}

/// What `c` runs is no higher than `top`, and lower when `g`.
fn below(c: &Runs, v: &Vec<usize>, top: usize, g: bool) -> (r: bool)
    ensures r ==> forall|x: int| 0 <= x < c@.len() ==> ((#[trigger] c@[x]).1 matches Some(j) ==> j < v@.len() && 0 < v@[j as int] <= top && (g ==> v@[j as int] < top)),
{
    let mut x: usize = 0;
    while x < c.len()
        invariant x <= c@.len(),
            forall|q: int| 0 <= q < x ==> ((#[trigger] c@[q]).1 matches Some(j) ==> j < v@.len() && 0 < v@[j as int] <= top && (g ==> v@[j as int] < top)),
        decreases c.len() - x,
    {
        if let Some(j) = c[x].1 {
            if j >= v.len() || v[j] == 0 || v[j] > top || (g && v[j] == top) { return false; }
        }
        x += 1;
    }
    true
}

/// The level `c` asks for (0: it runs something not light), at most 64 library fns deep.
fn level(c: &Runs, v: &Vec<usize>, g: bool) -> usize {
    let mut top: usize = if g { 0 } else { 1 };
    let mut x: usize = 0;
    while x < c.len()
        invariant top <= 64,
        decreases c.len() - x,
    {
        if let Some(j) = c[x].1 {
            if j >= v.len() || v[j] == 0 || v[j] > 64 { return 0; }
            if v[j] > top { top = v[j]; }
        }
        x += 1;
    }
    if g { if top >= 64 { 0 } else { top + 1 } } else { top }
}

/// The levels: all calm instances start light, and fall with what they run.
fn levels(t: &Vec<Runs>, k: &Vec<(bool, bool, bool)>) -> (v: Vec<usize>)
    requires t@.len() == k@.len(),
    ensures v@.len() == k@.len(),
{
    let n = k.len();
    let mut v: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == k@.len(), v@.len() == i,
        decreases n - i,
    { v.push(if k[i].2 { 1 } else { 0 }); i += 1; }
    let mut fuel: usize = n;
    let mut more = true;
    while more && fuel > 0
        invariant v@.len() == n, n == k@.len(), t@.len() == n,
        decreases fuel,
    {
        more = false;
        fuel -= 1;
        let mut i: usize = 0;
        while i < n
            invariant v@.len() == n, n == k@.len(), t@.len() == n,
            decreases n - i,
        {
            if v[i] > 0 && !k[i].0 {
                let l = level(&t[i], &v, k[i].1);
                if l == 0 || l > v[i] { v.set(i, l); more = true; }
            }
            i += 1;
        }
    }
    v
}

spec fn kinds_ok(m: MirCrate, pol: Policy, k: Seq<(bool, bool, bool)>) -> bool {
    k.len() == m.insts@.len() && forall|i: int| 0 <= i < k.len() ==> kind_ok(m, pol, i, #[trigger] k[i])
}

spec fn kind_ok(m: MirCrate, pol: Policy, i: int, r: (bool, bool, bool)) -> bool {
    (r.0 ==> stops(m, pol, i)) && r.1 == is_std(m, i) && (r.2 ==> calm(m, pol, i))
}

#[allow(unused_variables)] // `m` is the proof's
fn check(m: &MirCrate, Ghost(pol): Ghost<Policy>, t: &Vec<Runs>, k: &Vec<(bool, bool, bool)>, v: &Vec<usize>) -> (r: bool)
    requires rtable_ok(*m, pol, t@), kinds_ok(*m, pol, k@), v@.len() == k@.len(),
    ensures r ==> cert(*m, pol, v@),
{
    hide(calm); hide(is_std); hide(stops); hide(runs);
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), v@.len() == k@.len(), rtable_ok(*m, pol, t@), kinds_ok(*m, pol, k@),
            forall|q: int| 0 <= q < i && #[trigger] v@[q] > 0 ==> cert_at(*m, pol, v@, q),
        decreases v.len() - i,
    {
        proof { assert(kind_ok(*m, pol, i as int, k@[i as int])); assert(rrow_ok(*m, pol, i as int, t@[i as int])); }
        if v[i] > 0 {
            if !k[i].2 { return false; }
            if !k[i].0 && !below(&t[i], v, v[i], k[i].1) { return false; }
            proof {
                assert forall|j: int| #[trigger] link(*m, pol, i as int, j) implies 0 < v@[j] <= v@[i as int] && (is_std(*m, i as int) ==> v@[j] < v@[i as int]) by {
                    let b = m.insts@[i as int].body->Some_0;
                    let x = choose|x: int| 0 <= x < b.blocks@.len() && reached(b, x) && #[trigger] runs(*m, b, x) == Some(j);
                    assert(run_at(*m, pol, i as int, b, x, t@[i as int]@[x]));
                }
            }
        }
        i += 1;
    }
    true
}

// ------------------------------------------------------------------ the check

/// The last pair, on a way from `i` through `j` to what is not light, whose first is no library instance: where the drop is
/// (a message only).
fn cause(m: &MirCrate, t: &Vec<Runs>, v: &Vec<usize>, i: usize, j: usize) -> (r: (usize, usize)) {
    let mut seen: Vec<usize> = Vec::new();
    let mut r = (i, j);
    let mut at = j;
    let mut fuel: usize = 64;
    while fuel > 0
        decreases fuel,
    {
        fuel -= 1;
        seen.push(at);
        let mut next = at;
        if at < t.len() {
            let mut x: usize = 0;
            while x < t[at].len()
                invariant at < t@.len(),
                decreases t@[at as int]@.len() - x,
            {
                if let Some(q) = t[at][x].1 { if q < v.len() && v[q] == 0 && !crate::budget_cover::has_ty(&seen, q) { next = q; break; } }
                x += 1;
            }
        }
        if next == at { return r; }
        if at < m.insts.len() && !crate::budget_cover::is_lib(&m.insts[at].krate) { r = (at, next); }
        at = next;
    }
    r
}

/// The lines instance `i` needs go to `out`; none proves `body_frees`.
#[allow(unused_variables)] // `pol` is the proof's
fn body_unfreed(m: &MirCrate, pol: &Policy, c: &Runs, t: &Vec<Runs>, k: &Vec<(bool, bool, bool)>, v: &Vec<usize>, i: usize, b: &Body, out: &mut Vec<u8>)
    requires i < m.insts@.len(), runs_ok(*m, *pol, i as int, *b, c@), kinds_ok(*m, *pol, k@), cert(*m, *pol, v@),
    ensures final(out)@.len() >= old(out)@.len(), final(out)@.len() == 0 ==> body_frees(*m, *pol, i as int, *b),
{
    hide(light); hide(stops); hide(cert_at); hide(calm); hide(is_std);
    let ghost n0 = out@.len();
    let mut x: usize = 0;
    while x < c.len()
        invariant x <= c@.len(), out@.len() >= n0, i < m.insts@.len(), runs_ok(*m, *pol, i as int, *b, c@), kinds_ok(*m, *pol, k@), cert(*m, *pol, v@),
            out@.len() == 0 ==> forall|q: int| 0 <= q < x && reached(*b, q) ==> #[trigger] block_frees(*m, *pol, i as int, *b, q),
        decreases c.len() - x,
    {
        proof { assert(run_at(*m, *pol, i as int, *b, x as int, c@[x as int])); }
        match c[x].1 {
            Some(j) => if j >= m.insts.len() {
                crate::text::put(out, b"an instance past the table");
                out.push(10);
            } else {
                proof { assert(kind_ok(*m, *pol, j as int, k@[j as int])); }
                if k[j].0 {
                } else if v[j] > 0 {
                    proof { lemma_light(*m, *pol, v@, j as int); }
                } else {
                    let (p, q) = cause(m, t, v, i, j);
                    if p < m.insts.len() && q < m.insts.len() {
                        let l = line(m, p, q);
                        crate::text::put(out, l.as_slice());
                    }
                    out.push(10);
                }
            },
            None => if c[x].0 && matches!(b.blocks[x].terminator.kind, TerminatorKind::Drop { .. }) {
                crate::text::put(out, m.insts[i].key.as_slice());
                crate::text::put(out, b" drops a value whose glue the dump does not name");
                out.push(10);
            },
        }
        x += 1;
    }
}

/// The pairs of a budgeted fn and what it runs that may free many things, one line each; none proves `drops_paid`.
pub fn unfreed(m: &MirCrate, pol: &Policy) -> (r: Vec<u8>)
    ensures r@.len() == 0 ==> drops_paid(*m, *pol),
{
    let (a, f) = fixeds(m, pol);
    let t = run_table(m, pol);
    let mut k: Vec<(bool, bool, bool)> = Vec::new();
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant
            i <= m.insts@.len(), k@.len() == i, a@.len() == m.insts@.len(), f@.len() == a@.len(), rtable_ok(*m, *pol, t@),
            forall|q: int| 0 <= q < a@.len() && #[trigger] a@[q] ==> answered(*m, *pol, q),
            forall|q: int| 0 <= q < f@.len() && #[trigger] f@[q] ==> exists|n: nat| #[trigger] fixed_n(*m, *pol, q, n),
            forall|q: int| 0 <= q < i ==> kind_ok(*m, *pol, q, #[trigger] k@[q]),
        decreases m.insts.len() - i,
    {
        proof { assert(rrow_ok(*m, *pol, i as int, t@[i as int])); }
        let r = kind(m, pol, i, a[i], f[i], &t[i]);
        k.push(r);
        i += 1;
    }
    let v = levels(&t, &k);
    let mut out: Vec<u8> = Vec::new();
    if !check(m, Ghost(*pol), &t, &k, &v) {
        crate::text::put(&mut out, b"the levels do not check");
        out.push(10);
        return out;
    }
    let mut w = crate::budget_cover::Seen { ok: Vec::new(), no: Vec::new() };
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant
            i <= m.insts@.len(), crate::budget_cover::clean(*m, w.ok@, w.ok@), rtable_ok(*m, *pol, t@), kinds_ok(*m, *pol, k@), cert(*m, *pol, v@),
            out@.len() == 0 ==> forall|q: int| 0 <= q < i && #[trigger] budget_inst(*m, q) ==> body_frees(*m, *pol, q, m.insts@[q].body->Some_0),
        decreases m.insts.len() - i,
    {
        if let Some(b) = &m.insts[i].body {
            if !crate::budget_cover::is_lib(&m.insts[i].krate) && crate::budget_cover::budgeted_x(m, &mut w, b)
                && !crate::budget_cover::is_ghost(m, i) {
                proof { assert(rrow_ok(*m, *pol, i as int, t@[i as int])); }
                body_unfreed(m, pol, &t[i], &t, &k, &v, i, b, &mut out);
            }
        }
        i += 1;
    }
    out
}

} // verus!
