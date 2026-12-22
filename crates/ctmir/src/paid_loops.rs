//! Every step is paid where it is made (RCA 2026-12-22-flat-ticks): in a budgeted body each loop calls, on each round, a
//! fn that ticks, and each call goes to a fn that takes the Budget, that cannot loop, or that the policy lists as
//! `counted`. So a flat tick before a loop, or before a call into a loop that takes no Budget, is refused, whether or not
//! `cost_rel_mir` can read the body. The rule reads the bodies' graphs alone. It does not say how much a tick pays
//! (`cost_rel_mir` does), a library fn's steps are its caller's (`lib_crate`), and a `Drop` is `paid_drops`'s.
#[allow(unused_imports)]
use crate::budget_cover::*;
#[allow(unused_imports)]
use crate::json::bytes_eq;
#[allow(unused_imports)]
use crate::lower_fn::*;
use crate::mir::*;
#[allow(unused_imports)]
use crate::policy::*;
#[allow(unused_imports)]
use crate::sem::*;
use vstd::prelude::*;

verus! {

pub open spec fn tick_name() -> Seq<u8> { b"byteq::budget::tick"@ }

pub open spec fn is_call(k: TerminatorKind) -> bool { k is Call }

/// The instance block `x` of `b` calls.
pub open spec fn callee(m: MirCrate, b: Body, x: int) -> Option<int> {
    match b.blocks@[x].terminator.kind {
        TerminatorKind::Call { func, .. } => match callee_of(m, func) { Some(r) => Some(r.0 as int), None => None },
        _ => None,
    }
}

/// Block `x` of `b` jumps to block `y` (no unwinding: a panic aborts the run).
pub open spec fn edge(b: Body, x: int, y: int) -> bool {
    0 <= x < b.blocks@.len() && 0 <= y < b.blocks@.len()
        && exists|q: int| 0 <= q < succ_seq(b.blocks@[x].terminator.kind).len() && #[trigger] succ_seq(b.blocks@[x].terminator.kind)[q] == y
}

/// The blocks a run of `b` may pass, in order.
pub open spec fn path(b: Body, p: Seq<int>) -> bool {
    p.len() > 0 && 0 <= p[0] < b.blocks@.len() && forall|k: int| 0 <= k < p.len() - 1 ==> edge(b, #[trigger] p[k], p[k + 1])
}

pub open spec fn cycle(b: Body, p: Seq<int>) -> bool { path(b, p) && p.len() > 1 && p[0] == p.last() }

/// `p` runs `b` from its entry to a return.
pub open spec fn whole(b: Body, p: Seq<int>) -> bool {
    path(b, p) && p[0] == 0 && b.blocks@[p.last()].terminator.kind is Return
}

/// Every return of instance `i` comes after a tick, at most `n` calls deep.
pub open spec fn ticks_n(m: MirCrate, i: int, n: nat) -> bool
    decreases n,
{
    &&& 0 <= i < m.insts@.len()
    &&& m.insts@[i].key@ == tick_name() || n > 0 && (m.insts@[i].body matches Some(b) && forall|p: Seq<int>| #[trigger] whole(b, p)
        ==> exists|k: int| 0 <= k < p.len() && (callee(m, b, #[trigger] p[k]) matches Some(j) && ticks_n(m, j, (n - 1) as nat)))
}

/// Block `x` of `b` calls a fn that ticks.
pub open spec fn pays(m: MirCrate, b: Body, x: int) -> bool {
    callee(m, b, x) matches Some(j) && ticks_all(m, j)
}

pub open spec fn ticks_all(m: MirCrate, j: int) -> bool { exists|n: nat| #[trigger] ticks_n(m, j, n) }

proof fn lemma_pays(m: MirCrate, b: Body, x: int, j: int, n: nat)
    requires callee(m, b, x) == Some(j), ticks_n(m, j, n),
    ensures pays(m, b, x),
{
}

/// `t` is `Tracked<&mut Budget>`, or another struct of one.
pub open spec fn budget_arg(m: MirCrate, t: Ty) -> bool {
    exists|k: int, u: Ty| 0 <= k < m.tys@.len() && (#[trigger] m.tys@[k]).id == t && #[trigger] budget_ref(m, u)
        && (m.tys@[k].kind matches TyKind::RigidTy(RigidTy::Adt(_, gs)) && args_hold(gs.0@, u))
}

pub open spec fn budget_ref(m: MirCrate, u: Ty) -> bool {
    exists|k: int| 0 <= k < m.tys@.len() && (#[trigger] m.tys@[k]).id == u
        && (m.tys@[k].kind matches TyKind::RigidTy(RigidTy::Ref(_, v, Mutability::Mut)) && is_budget(m, v))
}

/// Instance `i` is given the Budget: its own body answers for its steps, in this dump or in its crate's.
pub open spec fn takes(m: MirCrate, i: int) -> bool {
    match m.insts@[i].body {
        Some(b) => exists|a: int| 1 <= a <= b.arg_count && a < b.locals@.len() && budget_arg(m, (#[trigger] b.locals@[a]).ty),
        None => m.insts@[i].fn_sig matches Some(s) && exists|a: int| 0 <= a < s.inputs_and_output@.len() - 1
            && budget_arg(m, #[trigger] s.inputs_and_output@[a]),
    }
}

/// A call to instance `j` leaves no step unpaid, but for a body that makes at most a fixed number of them (`fixed_n`).
pub open spec fn answered(m: MirCrate, pol: Policy, j: int) -> bool {
    0 <= j < m.insts@.len() && (lib_crate(m.insts@[j].krate@) || has(pol.counted@, m.insts@[j].key@) || takes(m, j))
}

/// Instance `i` has no loop, and neither has any fn it calls, at most `n` calls deep: its steps are at most the size of
/// its code.
pub open spec fn fixed_n(m: MirCrate, pol: Policy, i: int, n: nat) -> bool
    decreases n,
{
    &&& n > 0 && 0 <= i < m.insts@.len()
    &&& m.insts@[i].body matches Some(b) && (forall|p: Seq<int>| !#[trigger] cycle(b, p))
        && forall|x: int| 0 <= x < b.blocks@.len() && is_call((#[trigger] b.blocks@[x]).terminator.kind)
            ==> (callee(m, b, x) matches Some(j) && (answered(m, pol, j) || fixed_n(m, pol, j, (n - 1) as nat)))
}

pub open spec fn call_ok(m: MirCrate, pol: Policy, b: Body, x: int) -> bool {
    callee(m, b, x) matches Some(j) && (answered(m, pol, j) || exists|n: nat| #[trigger] fixed_n(m, pol, j, n))
}

pub open spec fn body_paid(m: MirCrate, pol: Policy, b: Body) -> bool {
    &&& forall|p: Seq<int>| #[trigger] cycle(b, p) ==> exists|k: int| 0 <= k < p.len() && pays(m, b, #[trigger] p[k])
    &&& forall|x: int| 0 <= x < b.blocks@.len() && is_call((#[trigger] b.blocks@[x]).terminator.kind) ==> call_ok(m, pol, b, x)
}

/// Instance `i` calls instance `j`.
pub open spec fn calls(m: MirCrate, i: int, j: int) -> bool {
    0 <= i < m.insts@.len() && 0 <= j < m.insts@.len()
        && (m.insts@[i].body matches Some(b) && exists|x: int| 0 <= x < b.blocks@.len() && #[trigger] callee(m, b, x) == Some(j))
}

/// Budgeted instances that call each other round.
pub open spec fn ring(m: MirCrate, p: Seq<int>) -> bool {
    &&& p.len() > 1 && p[0] == p.last()
    &&& forall|k: int| 0 <= k < p.len() ==> 0 <= #[trigger] p[k] < m.insts@.len() && budget_inst(m, p[k])
    &&& forall|k: int| 0 <= k < p.len() - 1 ==> calls(m, #[trigger] p[k], p[k + 1])
}

/// **Paid where made**: every budgeted body of the dump ticks on each round of each loop, hands the Budget to every callee
/// that can loop (but for the `counted` ones, whose fixed work is ticked beside the call), and ticks on each round of a
/// recursion.
pub open spec fn steps_paid(m: MirCrate, pol: Policy) -> bool {
    &&& forall|i: int| 0 <= i < m.insts@.len() && #[trigger] budget_inst(m, i)
        ==> body_paid(m, pol, m.insts@[i].body->Some_0)
    &&& forall|p: Seq<int>| #[trigger] ring(m, p) ==> exists|k: int| 0 <= k < p.len() && ticks_all(m, #[trigger] p[k])
}

// ------------------------------------------------------------------ the certificates: found unproved, then checked

/// Per block of a body: whether it calls, and the instance it calls.
type Calls = Vec<(bool, Option<usize>)>;

spec fn call_at(m: MirCrate, b: Body, x: int, c: (bool, Option<usize>)) -> bool {
    &&& c.0 == is_call(b.blocks@[x].terminator.kind)
    &&& callee(m, b, x) == match c.1 { Some(j) => Some(j as int), None => None::<int> }
}

spec fn calls_ok(m: MirCrate, b: Body, c: Seq<(bool, Option<usize>)>) -> bool {
    c.len() == b.blocks@.len() && forall|x: int| 0 <= x < c.len() ==> call_at(m, b, x, #[trigger] c[x])
}

spec fn table_ok(m: MirCrate, t: Seq<Calls>) -> bool {
    t.len() == m.insts@.len() && forall|i: int| 0 <= i < t.len() ==> row_ok(m, i, #[trigger] t[i])
}

spec fn row_ok(m: MirCrate, i: int, c: Calls) -> bool { m.insts@[i].body matches Some(b) ==> calls_ok(m, b, c@) }

fn body_calls(m: &MirCrate, b: &Body) -> (c: Calls)
    ensures calls_ok(*m, *b, c@),
{
    let mut c: Calls = Vec::new();
    let mut x: usize = 0;
    while x < b.blocks.len()
        invariant x <= b.blocks@.len(), c@.len() == x, forall|q: int| 0 <= q < x ==> call_at(*m, *b, q, #[trigger] c@[q]),
        decreases b.blocks.len() - x,
    {
        let v = match &b.blocks[x].terminator.kind {
            TerminatorKind::Call { func, .. } => match crate::look::x_callee_of(m, func) {
                Some((j, _)) => (true, Some(j)),
                None => (true, None),
            },
            _ => (false, None),
        };
        c.push(v);
        x += 1;
    }
    c
}

fn table(m: &MirCrate) -> (t: Vec<Calls>)
    ensures table_ok(*m, t@),
{
    let mut t: Vec<Calls> = Vec::new();
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant i <= m.insts@.len(), t@.len() == i, forall|q: int| 0 <= q < i ==> row_ok(*m, q, #[trigger] t@[q]),
        decreases m.insts.len() - i,
    {
        let c = match &m.insts[i].body { Some(b) => body_calls(m, b), None => Vec::new() };
        t.push(c);
        i += 1;
    }
    t
}

/// `lv[j]`, 0 out of range.
spec fn at(lv: Seq<usize>, j: int) -> int { if 0 <= j < lv.len() { lv[j] as int } else { 0 } }

fn at_x(lv: &Vec<usize>, j: usize) -> (r: usize)
    ensures r == at(lv@, j as int),
{
    if j < lv.len() { lv[j] } else { 0 }
}

/// Block `x` calls an instance of level 1 to `top`.
spec fn low(c: Seq<(bool, Option<usize>)>, lv: Seq<usize>, top: int, x: int) -> bool {
    c[x].1 matches Some(j) && 1 <= at(lv, j as int) <= top
}

fn low_x(c: &Calls, lv: &Vec<usize>, top: usize, x: usize) -> (r: bool)
    ensures r == (x < c@.len() && low(c@, lv@, top as int, x as int)),
{
    if x >= c.len() { return false; }
    match c[x].1 { Some(j) => { let v = at_x(lv, j); 1 <= v && v <= top }, None => false }
}

// ---- every return comes after a tick

/// `s` holds the entry, no return, and every block a block of it jumps to, unless that one calls low.
spec fn shut(b: Body, c: Seq<(bool, Option<usize>)>, lv: Seq<usize>, top: int, s: Seq<bool>) -> bool {
    &&& s.len() == b.blocks@.len() && s.len() > 0 && s[0]
    &&& forall|x: int| 0 <= x < s.len() && #[trigger] s[x] && !low(c, lv, top, x) ==> shut_at(b, s, x)
}

spec fn shut_at(b: Body, s: Seq<bool>, x: int) -> bool {
    &&& !(b.blocks@[x].terminator.kind is Return)
    &&& forall|q: int| 0 <= q < succ_seq(b.blocks@[x].terminator.kind).len() && (#[trigger] succ_seq(b.blocks@[x].terminator.kind)[q]) < s.len()
        ==> s[succ_seq(b.blocks@[x].terminator.kind)[q] as int]
}

/// A run in `s` stays there until it calls low.
proof fn lemma_shut(b: Body, c: Seq<(bool, Option<usize>)>, lv: Seq<usize>, top: int, s: Seq<bool>, p: Seq<int>, k: int)
    requires
        shut(b, c, lv, top, s), path(b, p), p[0] == 0, 0 <= k < p.len(),
        forall|q: int| 0 <= q < p.len() ==> !low(c, lv, top, #[trigger] p[q]),
    ensures 0 <= p[k] < s.len(), s[p[k]],
    decreases k,
{
    if k > 0 {
        lemma_shut(b, c, lv, top, s, p, k - 1);
        assert(edge(b, p[k - 1], p[k - 1 + 1]));
        assert(shut_at(b, s, p[k - 1]));
    }
}

/// The blocks reached from the entry without calling low (unproved: `shut_x` checks it).
fn reach(b: &Body, c: &Calls, lv: &Vec<usize>, top: usize) -> (s: Vec<bool>) {
    let n = b.blocks.len();
    let mut s: Vec<bool> = Vec::new();
    let mut st: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < n
        invariant s@.len() == x, x <= n,
        decreases n - x,
    { s.push(x == 0); x += 1; }
    if n > 0 { st.push(0); }
    let mut left: usize = n;
    while left > 0
        invariant s@.len() == n, n == b.blocks@.len(),
        decreases left,
    {
        left -= 1;
        let x = match st.pop() { Some(x) => x, None => return s };
        if x < n && !low_x(c, lv, top, x) {
            let v = succs(&b.blocks[x].terminator.kind);
            let mut q: usize = 0;
            while q < v.len()
                invariant s@.len() == n,
                decreases v.len() - q,
            {
                let y = v[q];
                if y < n && !s[y] { s.set(y, true); st.push(y); }
                q += 1;
            }
        }
    }
    s
}

fn shut_x(b: &Body, c: &Calls, lv: &Vec<usize>, top: usize, s: &Vec<bool>) -> (r: bool)
    requires c@.len() == b.blocks@.len(),
    ensures r ==> shut(*b, c@, lv@, top as int, s@),
{
    if s.len() != b.blocks.len() || s.len() == 0 || !s[0] { return false; }
    let mut x: usize = 0;
    while x < s.len()
        invariant
            s@.len() == b.blocks@.len(), c@.len() == b.blocks@.len(), x <= s@.len(),
            forall|q: int| 0 <= q < x && #[trigger] s@[q] && !low(c@, lv@, top as int, q) ==> shut_at(*b, s@, q),
        decreases s.len() - x,
    {
        if s[x] && !low_x(c, lv, top, x) {
            if matches!(b.blocks[x].terminator.kind, TerminatorKind::Return) { return false; }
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

/// `lv` is a certificate: a level `l` instance is `tick`, or its returns come after a call to a lower one.
spec fn ticks_cert(m: MirCrate, t: Seq<Calls>, lv: Seq<usize>) -> bool {
    lv.len() == m.insts@.len() && forall|i: int| 0 <= i < lv.len() && (#[trigger] lv[i]) > 0 ==> ticks_at(m, t, lv, i)
}

spec fn ticks_at(m: MirCrate, t: Seq<Calls>, lv: Seq<usize>, i: int) -> bool {
    m.insts@[i].key@ == tick_name() || (m.insts@[i].body matches Some(b) && closes(b, t[i]@, lv, lv[i] - 1))
}

spec fn closes(b: Body, c: Seq<(bool, Option<usize>)>, lv: Seq<usize>, top: int) -> bool { exists|s: Seq<bool>| #[trigger] shut(b, c, lv, top, s) }

proof fn lemma_ticks(m: MirCrate, t: Seq<Calls>, lv: Seq<usize>, i: int, n: nat)
    requires table_ok(m, t), ticks_cert(m, t, lv), 0 <= i < lv.len(), 0 < lv[i] <= n,
    ensures ticks_n(m, i, n),
    decreases n,
{
    assert(ticks_at(m, t, lv, i));
    if m.insts@[i].key@ != tick_name() {
        let b = m.insts@[i].body->Some_0;
        let c = t[i]@;
        let top = lv[i] - 1;
        let s = choose|s: Seq<bool>| #[trigger] shut(b, c, lv, top, s);
        assert(row_ok(m, i, t[i]));
        assert forall|p: Seq<int>| #[trigger] whole(b, p) implies exists|k: int| 0 <= k < p.len()
            && (callee(m, b, #[trigger] p[k]) matches Some(j) && ticks_n(m, j, (n - 1) as nat)) by {
            if forall|q: int| 0 <= q < p.len() ==> !low(c, lv, top, #[trigger] p[q]) {
                lemma_shut(b, c, lv, top, s, p, p.len() - 1);
                assert(shut_at(b, s, p.last()));
                assert(false);
            }
            let k = choose|q: int| 0 <= q < p.len() && low(c, lv, top, #[trigger] p[q]);
            lemma_path_in(b, p, k);
            assert(call_at(m, b, p[k], c[p[k]]));
            let j = c[p[k]].1->Some_0 as int;
            lemma_ticks(m, t, lv, j, (n - 1) as nat);
        }
    }
}

proof fn lemma_path_in(b: Body, p: Seq<int>, k: int)
    requires path(b, p), 0 <= k < p.len(),
    ensures 0 <= p[k] < b.blocks@.len(),
{
    if k > 0 { assert(edge(b, p[k - 1], p[k - 1 + 1])); }
}

/// Levels by rounds, `tick` at 1.
fn ticks(m: &MirCrate, t: &Vec<Calls>) -> (lv: Vec<usize>)
    requires table_ok(*m, t@),
    ensures ticks_cert(*m, t@, lv@),
{
    let n = m.insts.len();
    let mut lv: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == m.insts@.len(), lv@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] lv@[q]) <= 1 && (lv@[q] > 0 ==> m.insts@[q].key@ == tick_name()),
        decreases n - i,
    {
        lv.push(if bytes_eq(m.insts[i].key.as_slice(), b"byteq::budget::tick") { 1 } else { 0 });
        i += 1;
    }
    let mut l: usize = 1;
    let mut more = true;
    while more && l < n
        invariant
            n == m.insts@.len(), lv@.len() == n, table_ok(*m, t@), ticks_cert(*m, t@, lv@), 1 <= l,
            forall|q: int| 0 <= q < n ==> (#[trigger] lv@[q]) <= l,
        decreases n - l,
    {
        more = false;
        let ghost v0 = lv@;
        let mut i: usize = 0;
        while i < n
            invariant
                n == m.insts@.len(), lv@.len() == n, v0.len() == n, i <= n, l < n, table_ok(*m, t@), ticks_cert(*m, t@, lv@), 1 <= l,
                forall|q: int| 0 <= q < n ==> (#[trigger] lv@[q]) <= l + 1,
            decreases n - i,
        {
            if lv[i] == 0 {
                if let Some(b) = &m.insts[i].body {
                    proof { assert(row_ok(*m, i as int, t@[i as int])); }
                    let s = reach(b, &t[i], &lv, l);
                    if shut_x(b, &t[i], &lv, l, &s) {
                        let ghost o = lv@;
                        lv.set(i, l + 1);
                        more = true;
                        proof {
                            assert forall|x: int| 0 <= x < lv@.len() && (#[trigger] lv@[x]) > 0 implies ticks_at(*m, t@, lv@, x) by {
                                if x == i {
                                    lemma_shut_keep(*b, t@[x]@, o, lv@, l as int, s@, i as int, (l + 1) as usize);
                                    assert(shut(*b, t@[x]@, lv@, lv@[x] - 1, s@));
                                } else {
                                    assert(ticks_at(*m, t@, o, x));
                                    if m.insts@[x].key@ != tick_name() {
                                        let bx = m.insts@[x].body->Some_0;
                                        let sx = choose|s: Seq<bool>| #[trigger] shut(bx, t@[x]@, o, o[x] - 1, s);
                                        lemma_shut_keep(bx, t@[x]@, o, lv@, o[x] - 1, sx, i as int, (l + 1) as usize);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        l += 1;
    }
    lv
}

/// A level given to an instance that had none keeps the other certificates: whatever called low still does.
proof fn lemma_shut_keep(b: Body, c: Seq<(bool, Option<usize>)>, o: Seq<usize>, v: Seq<usize>, top: int, s: Seq<bool>, i: int, l: usize)
    requires shut(b, c, o, top, s), 0 <= i < o.len(), o[i] == 0, v == o.update(i, l),
    ensures shut(b, c, v, top, s),
{
    assert forall|x: int| 0 <= x < s.len() && #[trigger] s[x] && !low(c, v, top, x) implies shut_at(b, s, x) by {
        assert(low(c, o, top, x) ==> low(c, v, top, x));
    }
}

// ---- no loop but those with a call that pays

/// `r` ranks the blocks: each jumps only to lower ones or to one that calls low (`lv` all zero: every block counts).
spec fn ranked(b: Body, c: Seq<(bool, Option<usize>)>, lv: Seq<usize>, r: Seq<usize>) -> bool {
    r.len() == b.blocks@.len() && c.len() == r.len() && forall|x: int| 0 <= x < r.len() && !#[trigger] low(c, lv, usize::MAX as int, x) ==> ranked_at(b, c, lv, r, x)
}

spec fn ranked_at(b: Body, c: Seq<(bool, Option<usize>)>, lv: Seq<usize>, r: Seq<usize>, x: int) -> bool {
    forall|q: int| 0 <= q < succ_seq(b.blocks@[x].terminator.kind).len() ==> falls(c, lv, r, x, #[trigger] succ_seq(b.blocks@[x].terminator.kind)[q] as int)
}

spec fn falls(c: Seq<(bool, Option<usize>)>, lv: Seq<usize>, r: Seq<usize>, x: int, y: int) -> bool {
    0 <= y < r.len() && (low(c, lv, usize::MAX as int, y) || r[y] < r[x])
}

proof fn lemma_ranked(b: Body, c: Seq<(bool, Option<usize>)>, lv: Seq<usize>, r: Seq<usize>, p: Seq<int>, k: int)
    requires ranked(b, c, lv, r), path(b, p), 0 < k < p.len(), forall|q: int| 0 <= q < p.len() ==> !low(c, lv, usize::MAX as int, #[trigger] p[q]),
    ensures 0 <= p[k] < r.len(), r[p[k]] < r[p[0]],
    decreases k,
{
    if k > 1 { lemma_ranked(b, c, lv, r, p, k - 1); }
    assert(edge(b, p[k - 1], p[k - 1 + 1]));
    assert(!low(c, lv, usize::MAX as int, p[k - 1]));
    assert(ranked_at(b, c, lv, r, p[k - 1]));
    assert(!low(c, lv, usize::MAX as int, p[k]));
}

/// A rank per block, by peeling those whose jumps are all to ranked ones (unproved: `ranked_x` checks it).
fn rank(b: &Body, c: &Calls, lv: &Vec<usize>) -> (r: Vec<usize>) {
    let n = b.blocks.len();
    let mut r: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < n
        invariant r@.len() == x, x <= n,
        decreases n - x,
    { r.push(0); x += 1; }
    let mut l: usize = 1;
    let mut more = true;
    while more && l <= n && l < usize::MAX
        invariant r@.len() == n, n == b.blocks@.len(),
        decreases usize::MAX - l,
    {
        more = false;
        let mut x: usize = n;
        while x > 0
            invariant r@.len() == n, n == b.blocks@.len(), x <= n,
            decreases x,
        {
            x -= 1;
            if r[x] == 0 {
                let v = succs(&b.blocks[x].terminator.kind);
                let mut all = true;
                let mut top: usize = 0;
                let mut q: usize = 0;
                while q < v.len()
                    invariant r@.len() == n,
                    decreases v.len() - q,
                {
                    let y = v[q];
                    if !low_x(c, lv, usize::MAX, y) {
                        if y >= n || r[y] == 0 { all = false; } else if r[y] > top { top = r[y]; }
                    }
                    q += 1;
                }
                if all && top < usize::MAX { r.set(x, top + 1); more = true; }
            }
        }
        l += 1;
    }
    r
}

fn ranked_x(b: &Body, c: &Calls, lv: &Vec<usize>, r: &Vec<usize>) -> (ok: bool)
    ensures ok ==> ranked(*b, c@, lv@, r@),
{
    if r.len() != b.blocks.len() || c.len() != r.len() { return false; }
    let mut x: usize = 0;
    while x < r.len()
        invariant
            r@.len() == b.blocks@.len(), c@.len() == r@.len(), x <= r@.len(),
            forall|q: int| 0 <= q < x && !#[trigger] low(c@, lv@, usize::MAX as int, q) ==> ranked_at(*b, c@, lv@, r@, q),
        decreases r.len() - x,
    {
        if !low_x(c, lv, usize::MAX, x) {
            let v = succs(&b.blocks[x].terminator.kind);
            let mut q: usize = 0;
            while q < v.len()
                invariant q <= v@.len(), x < r@.len(), r@.len() == c@.len(), forall|z: int| 0 <= z < q ==> falls(c@, lv@, r@, x as int, #[trigger] v@[z] as int),
                decreases v.len() - q,
            {
                let y = v[q];
                if y >= r.len() || !(low_x(c, lv, usize::MAX, y) || r[y] < r[x]) { return false; }
                q += 1;
            }
        }
        x += 1;
    }
    true
}

// ---- the callees

fn args_ref(m: &MirCrate, gs: &Vec<GenericArgKind>) -> (r: bool)
    ensures r ==> exists|u: Ty| #[trigger] budget_ref(*m, u) && args_hold(gs@, u),
{
    let mut g: usize = 0;
    while g < gs.len()
        decreases gs.len() - g,
    {
        if let GenericArgKind::Type(u) = &gs[g] {
            if budget_ref_x(m, *u) { proof { assert(gs@[g as int] == GenericArgKind::Type(*u)); } return true; }
        }
        g += 1;
    }
    false
}

fn budget_ref_x(m: &MirCrate, u: Ty) -> (r: bool)
    ensures r ==> budget_ref(*m, u),
{
    let mut k: usize = 0;
    while k < m.tys.len()
        decreases m.tys.len() - k,
    {
        if m.tys[k].id == u {
            if let TyKind::RigidTy(RigidTy::Ref(_, v, Mutability::Mut)) = &m.tys[k].kind { if crate::budget_cover::is_budget_x(m, *v) { return true; } }
        }
        k += 1;
    }
    false
}

/// Whether type `t` is `budget_arg` (`Some(false)`: not found to be).
fn budget_arg_x(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r ==> budget_arg(*m, t),
{
    let mut k: usize = 0;
    while k < m.tys.len()
        decreases m.tys.len() - k,
    {
        if m.tys[k].id == t {
            if let TyKind::RigidTy(RigidTy::Adt(_, gs)) = &m.tys[k].kind { if args_ref(m, &gs.0) { return true; } }
        }
        k += 1;
    }
    false
}

fn takes_x(m: &MirCrate, i: usize) -> (r: bool)
    requires i < m.insts@.len(),
    ensures r ==> takes(*m, i as int),
{
    match &m.insts[i].body {
        Some(b) => {
            let mut a: usize = 1;
            while a <= b.arg_count && a < b.locals.len()
                invariant 1 <= a, i < m.insts@.len(), m.insts@[i as int].body == Some(*b),
                decreases b.locals.len() - a,
            {
                if budget_arg_x(m, b.locals[a].ty) { proof { assert(budget_arg(*m, b.locals@[a as int].ty)); } return true; }
                a += 1;
            }
            false
        },
        None => match &m.insts[i].fn_sig {
            Some(s) => {
                let mut a: usize = 0;
                while a < s.inputs_and_output.len() && a < s.inputs_and_output.len() - 1
                    invariant i < m.insts@.len(), m.insts@[i as int].body is None, m.insts@[i as int].fn_sig == Some(*s),
                    decreases s.inputs_and_output.len() - a,
                {
                    if budget_arg_x(m, s.inputs_and_output[a]) { proof { assert(budget_arg(*m, s.inputs_and_output@[a as int])); } return true; }
                    a += 1;
                }
                false
            },
            None => false,
        },
    }
}

/// Per instance, whether it is `answered`.
fn answers(m: &MirCrate, pol: &Policy) -> (a: Vec<bool>)
    ensures a@.len() == m.insts@.len(), forall|i: int| 0 <= i < a@.len() && #[trigger] a@[i] ==> answered(*m, *pol, i),
{
    let mut a: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant i <= m.insts@.len(), a@.len() == i, forall|q: int| 0 <= q < i && #[trigger] a@[q] ==> answered(*m, *pol, q),
        decreases m.insts.len() - i,
    {
        let r = crate::budget_cover::is_lib(&m.insts[i].krate) || has_exec(&pol.counted, m.insts[i].key.as_slice()) || takes_x(m, i);
        a.push(r);
        i += 1;
    }
    a
}

/// `fx` is a certificate: a level `l` instance has no loop, and each call of it is answered or goes to a lower one.
spec fn fixed_cert(m: MirCrate, pol: Policy, t: Seq<Calls>, a: Seq<bool>, fx: Seq<usize>) -> bool {
    fx.len() == m.insts@.len() && forall|i: int| 0 <= i < fx.len() && (#[trigger] fx[i]) > 0 ==> fixed_at(m, t, a, fx, i)
}

spec fn fixed_at(m: MirCrate, t: Seq<Calls>, a: Seq<bool>, fx: Seq<usize>, i: int) -> bool {
    m.insts@[i].body matches Some(b) && (forall|p: Seq<int>| !#[trigger] cycle(b, p)) && calls_low(t[i]@, a, fx, fx[i] - 1)
}

spec fn calls_low(c: Seq<(bool, Option<usize>)>, a: Seq<bool>, fx: Seq<usize>, top: int) -> bool {
    forall|x: int| 0 <= x < c.len() && (#[trigger] c[x]).0 ==> (c[x].1 matches Some(j) && j < a.len() && (a[j as int] || 1 <= at(fx, j as int) <= top))
}

fn calls_low_x(c: &Calls, a: &Vec<bool>, fx: &Vec<usize>, top: usize) -> (r: Option<usize>)
    ensures r is None ==> calls_low(c@, a@, fx@, top as int), r matches Some(x) ==> x < c@.len(),
{
    let mut x: usize = 0;
    while x < c.len()
        invariant x <= c@.len(), forall|q: int| 0 <= q < x && (#[trigger] c@[q]).0
            ==> (c@[q].1 matches Some(j) && j < a@.len() && (a@[j as int] || 1 <= at(fx@, j as int) <= top)),
        decreases c.len() - x,
    {
        if c[x].0 {
            match c[x].1 {
                Some(j) => { if j >= a.len() { return Some(x); } let v = at_x(fx, j); if !(a[j] || 1 <= v && v <= top) { return Some(x); } },
                None => return Some(x),
            }
        }
        x += 1;
    }
    None
}

proof fn lemma_fixed(m: MirCrate, pol: Policy, t: Seq<Calls>, a: Seq<bool>, fx: Seq<usize>, i: int, n: nat)
    requires
        table_ok(m, t), fixed_cert(m, pol, t, a, fx), 0 <= i < fx.len(), 0 < fx[i] <= n,
        forall|q: int| 0 <= q < a.len() && #[trigger] a[q] ==> answered(m, pol, q),
    ensures fixed_n(m, pol, i, n),
    decreases n,
{
    assert(fixed_at(m, t, a, fx, i));
    assert(row_ok(m, i, t[i]));
    let b = m.insts@[i].body->Some_0;
    let c = t[i]@;
    assert forall|x: int| 0 <= x < b.blocks@.len() && is_call((#[trigger] b.blocks@[x]).terminator.kind) implies
        (callee(m, b, x) matches Some(j) && (answered(m, pol, j) || fixed_n(m, pol, j, (n - 1) as nat))) by {
        assert(call_at(m, b, x, c[x]));
        let j = c[x].1->Some_0 as int;
        if !a[j] { lemma_fixed(m, pol, t, a, fx, j, (n - 1) as nat); }
    }
}

/// No loop at all: ranked with no block set apart.
fn no_cycle(b: &Body, c: &Calls) -> (r: bool)
    ensures r ==> forall|p: Seq<int>| !#[trigger] cycle(*b, p),
{
    let z: Vec<usize> = Vec::new();
    let r = rank(b, c, &z);
    if ranked_x(b, c, &z, &r) {
        proof {
            assert forall|p: Seq<int>| !#[trigger] cycle(*b, p) by {
                if cycle(*b, p) { lemma_ranked(*b, c@, z@, r@, p, p.len() - 1); }
            }
        }
        true
    } else { false }
}

fn fixed(m: &MirCrate, Ghost(pol): Ghost<Policy>, t: &Vec<Calls>, a: &Vec<bool>) -> (fx: Vec<usize>)
    requires table_ok(*m, t@), a@.len() == m.insts@.len(),
    ensures fixed_cert(*m, pol, t@, a@, fx@),
{
    let n = m.insts.len();
    let mut nc: Vec<bool> = Vec::new();
    let mut fx: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == m.insts@.len(), nc@.len() == i, fx@.len() == i, t@.len() == n, a@.len() == n,
            forall|q: int| 0 <= q < i ==> #[trigger] fx@[q] == 0,
            forall|q: int| 0 <= q < i && #[trigger] nc@[q] ==> (m.insts@[q].body matches Some(b) && forall|p: Seq<int>| !#[trigger] cycle(b, p)),
        decreases n - i,
    {
        let v = match &m.insts[i].body { Some(b) => !a[i] && no_cycle(b, &t[i]), None => false };
        nc.push(v);
        fx.push(0);
        i += 1;
    }
    let mut l: usize = 0;
    let mut more = true;
    while more && l < n
        invariant
            n == m.insts@.len(), t@.len() == n, a@.len() == n, nc@.len() == n, fx@.len() == n, fixed_cert(*m, pol, t@, a@, fx@),
            forall|q: int| 0 <= q < n && #[trigger] nc@[q] ==> (m.insts@[q].body matches Some(b) && forall|p: Seq<int>| !#[trigger] cycle(b, p)),
        decreases n - l,
    {
        more = false;
        let mut i: usize = 0;
        while i < n
            invariant
                n == m.insts@.len(), t@.len() == n, a@.len() == n, nc@.len() == n, fx@.len() == n, l < n, i <= n, fixed_cert(*m, pol, t@, a@, fx@),
                forall|q: int| 0 <= q < n && #[trigger] nc@[q] ==> (m.insts@[q].body matches Some(b) && forall|p: Seq<int>| !#[trigger] cycle(b, p)),
            decreases n - i,
        {
            if fx[i] == 0 && nc[i] && calls_low_x(&t[i], a, &fx, l).is_none() {
                let ghost o = fx@;
                fx.set(i, l + 1);
                more = true;
                proof {
                    assert forall|x: int| 0 <= x < fx@.len() && (#[trigger] fx@[x]) > 0 implies fixed_at(*m, t@, a@, fx@, x) by {
                        if x != i { assert(fixed_at(*m, t@, a@, o, x)); }
                    }
                }
            }
            i += 1;
        }
        l += 1;
    }
    fx
}

/// No loop in `b` at all.
pub fn loopless(b: &Body) -> (r: bool)
    ensures r ==> forall|p: Seq<int>| !#[trigger] cycle(*b, p),
{
    let mut c: Calls = Vec::new();
    let mut x: usize = 0;
    while x < b.blocks.len()
        decreases b.blocks.len() - x,
    { c.push((false, None)); x += 1; }
    no_cycle(b, &c)
}

/// Per instance, whether it is `answered`, and whether it makes a fixed number of steps.
pub fn fixeds(m: &MirCrate, pol: &Policy) -> (r: (Vec<bool>, Vec<bool>))
    ensures
        r.0@.len() == m.insts@.len(), r.1@.len() == m.insts@.len(),
        forall|q: int| 0 <= q < r.0@.len() && #[trigger] r.0@[q] ==> answered(*m, *pol, q),
        forall|q: int| 0 <= q < r.1@.len() && #[trigger] r.1@[q] ==> exists|n: nat| #[trigger] fixed_n(*m, *pol, q, n),
{
    let t = table(m);
    let a = answers(m, pol);
    let fx = fixed(m, Ghost(*pol), &t, &a);
    let mut f: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < fx.len()
        invariant
            i <= fx@.len(), f@.len() == i, fx@.len() == m.insts@.len(), table_ok(*m, t@), fixed_cert(*m, *pol, t@, a@, fx@),
            forall|q: int| 0 <= q < a@.len() && #[trigger] a@[q] ==> answered(*m, *pol, q),
            forall|q: int| 0 <= q < i && #[trigger] f@[q] ==> exists|n: nat| #[trigger] fixed_n(*m, *pol, q, n),
        decreases fx.len() - i,
    {
        proof { if fx@[i as int] > 0 { lemma_fixed(*m, *pol, t@, a@, fx@, i as int, fx@[i as int] as nat); } }
        f.push(fx[i] > 0);
        i += 1;
    }
    (a, f)
}

// ---- the check

/// The message for a body with calls nothing answers for: each one's callee.
fn loopers(m: &MirCrate, c: &Calls, a: &Vec<bool>, fx: &Vec<usize>) -> (e: Vec<u8>) {
    let mut e = crate::pipeline::cat(b"calls without the Budget to fns that can loop:", b"");
    let mut said: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < c.len()
        decreases c.len() - x,
    {
        if c[x].0 {
            match c[x].1 {
                Some(j) => if j < m.insts.len() && j < a.len() && !a[j] && at_x(fx, j) == 0 && !crate::budget_cover::has_ty(&said, j) {
                    said.push(j);
                    crate::text::put(&mut e, b" ");
                    crate::text::put(&mut e, m.insts[j].key.as_slice());
                    crate::text::put(&mut e, b";");
                },
                None => crate::text::put(&mut e, b" one the dump does not resolve;"),
            }
        }
        x += 1;
    }
    e
}

/// Instance `i`'s calls that nothing answers for, or its loop that no tick pays; `None` proves `body_paid`.
fn body_err(m: &MirCrate, Ghost(pol): Ghost<Policy>, t: &Vec<Calls>, lv: &Vec<usize>, a: &Vec<bool>, fx: &Vec<usize>, i: usize, b: &Body) -> (r: Option<Vec<u8>>)
    requires
        i < m.insts@.len(), m.insts@[i as int].body == Some(*b), table_ok(*m, t@), ticks_cert(*m, t@, lv@), fixed_cert(*m, pol, t@, a@, fx@),
        a@.len() == m.insts@.len(), forall|q: int| 0 <= q < a@.len() && #[trigger] a@[q] ==> answered(*m, pol, q),
    ensures r is None ==> body_paid(*m, pol, *b),
{
    let c = &t[i];
    proof { assert(row_ok(*m, i as int, t@[i as int])); }
    let r = rank(b, c, lv);
    if !ranked_x(b, c, lv, &r) { return Some(crate::pipeline::cat(b"a loop no tick pays", b"")); }
    if calls_low_x(c, a, fx, usize::MAX).is_some() { return Some(loopers(m, c, a, fx)); }
    proof {
        assert forall|p: Seq<int>| #[trigger] cycle(*b, p) implies exists|k: int| 0 <= k < p.len() && pays(*m, *b, #[trigger] p[k]) by {
            if forall|q: int| 0 <= q < p.len() ==> !low(c@, lv@, usize::MAX as int, #[trigger] p[q]) {
                lemma_ranked(*b, c@, lv@, r@, p, p.len() - 1);
            }
            let k = choose|q: int| 0 <= q < p.len() && low(c@, lv@, usize::MAX as int, #[trigger] p[q]);
            lemma_path_in(*b, p, k);
            assert(call_at(*m, *b, p[k], c@[p[k]]));
            let j = c@[p[k]].1->Some_0 as int;
            lemma_ticks(*m, t@, lv@, j, lv@[j] as nat);
            assert(ticks_n(*m, j, lv@[j] as nat));
            lemma_pays(*m, *b, p[k], j, lv@[j] as nat);
        }
        assert forall|x: int| 0 <= x < b.blocks@.len() && is_call((#[trigger] b.blocks@[x]).terminator.kind) implies call_ok(*m, pol, *b, x) by {
            assert(call_at(*m, *b, x, c@[x]));
            let j = c@[x].1->Some_0 as int;
            if !a@[j] { lemma_fixed(*m, pol, t@, a@, fx@, j, fx@[j] as nat); }
        }
    }
    None
}

// ---- recursion

/// `o[i]`: instance `i` is budgeted and may return without a tick.
spec fn open_ok(m: MirCrate, o: Seq<bool>) -> bool {
    o.len() == m.insts@.len() && forall|i: int| 0 <= i < o.len() && !#[trigger] o[i]
        ==> !budget_inst(m, i) || ticks_all(m, i)
}

/// Each open instance calls only open ones of a lower rank.
spec fn sinks(t: Seq<Calls>, o: Seq<bool>, g: Seq<usize>) -> bool {
    g.len() == o.len() && t.len() == o.len() && forall|i: int| 0 <= i < o.len() && #[trigger] o[i] ==> sinks_at(t[i]@, o, g, g[i] as int)
}

spec fn sinks_at(c: Seq<(bool, Option<usize>)>, o: Seq<bool>, g: Seq<usize>, r: int) -> bool {
    forall|x: int| 0 <= x < c.len() ==> ((#[trigger] c[x]).1 matches Some(j) ==> j < o.len() && o[j as int] ==> g[j as int] < r)
}

proof fn lemma_ring(m: MirCrate, t: Seq<Calls>, o: Seq<bool>, g: Seq<usize>, p: Seq<int>, k: int)
    requires table_ok(m, t), sinks(t, o, g), ring(m, p), o.len() == m.insts@.len(), 0 < k < p.len(), forall|q: int| 0 <= q < p.len() ==> o[#[trigger] p[q]],
    ensures g[p[k]] < g[p[0]],
    decreases k,
{
    if k > 1 { lemma_ring(m, t, o, g, p, k - 1); }
    let (i, j) = (p[k - 1], p[k - 1 + 1]);
    assert(calls(m, i, j));
    assert(o[p[k - 1]] && o[p[k]]);
    assert(row_ok(m, i, t[i]));
    let b = m.insts@[i].body->Some_0;
    let x = choose|x: int| 0 <= x < b.blocks@.len() && #[trigger] callee(m, b, x) == Some(j);
    assert(call_at(m, b, x, t[i]@[x]));
    assert(sinks_at(t[i]@, o, g, g[i] as int));
}

/// The first call of `c` to an open instance not below `r`.
fn sinks_x(c: &Calls, o: &Vec<bool>, g: &Vec<usize>, r: usize) -> (e: bool)
    requires g@.len() == o@.len(),
    ensures e ==> sinks_at(c@, o@, g@, r as int),
{
    let mut x: usize = 0;
    while x < c.len()
        invariant x <= c@.len(), g@.len() == o@.len(), forall|q: int| 0 <= q < x ==> ((#[trigger] c@[q]).1 matches Some(j) ==> j < o@.len() && o@[j as int] ==> g@[j as int] < r),
        decreases c.len() - x,
    {
        if let Some(j) = c[x].1 { if j < o.len() && o[j] && g[j] >= r { return false; } }
        x += 1;
    }
    true
}

/// A rank per instance: one above the open ones it calls (unproved; `unpaid` checks it).
fn call_rank(t: &Vec<Calls>, o: &Vec<bool>) -> (g: Vec<usize>)
    requires t@.len() == o@.len(),
    ensures g@.len() == o@.len(),
{
    let n = o.len();
    let mut g: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, g@.len() == i,
        decreases n - i,
    { g.push(0); i += 1; }
    let mut l: usize = 0;
    let mut more = true;
    while more && l < n
        invariant g@.len() == n, n == o@.len(), t@.len() == n,
        decreases n - l,
    {
        more = false;
        let mut i: usize = 0;
        while i < n
            invariant g@.len() == n, n == o@.len(), t@.len() == n, l < n,
            decreases n - i,
        {
            if o[i] && !sinks_x(&t[i], o, &g, g[i]) && g[i] <= l { g.set(i, l + 1); more = true; }
            i += 1;
        }
        l += 1;
    }
    g
}

/// The open instances that call round, one line each; none proves `steps_paid`'s second half.
fn rings(m: &MirCrate, t: &Vec<Calls>, o: &Vec<bool>, out: &mut Vec<u8>)
    requires table_ok(*m, t@), open_ok(*m, o@),
    ensures
        final(out)@.len() >= old(out)@.len(),
        final(out)@.len() == 0 ==> forall|p: Seq<int>| #[trigger] ring(*m, p) ==> exists|k: int| 0 <= k < p.len()
            && ticks_all(*m, #[trigger] p[k]),
{
    let g = call_rank(t, o);
    let ghost out0 = out@.len();
    let mut i: usize = 0;
    while i < o.len()
        invariant
            i <= o@.len(), o@.len() == m.insts@.len(), g@.len() == o@.len(), t@.len() == o@.len(), out@.len() >= out0,
            out@.len() == 0 ==> forall|q: int| 0 <= q < i && #[trigger] o@[q] ==> sinks_at(t@[q]@, o@, g@, g@[q] as int),
        decreases o.len() - i,
    {
        if o[i] && !sinks_x(&t[i], o, &g, g[i]) {
            crate::text::put(out, m.insts[i].name.as_slice());
            crate::text::put(out, b": a recursion no tick pays");
            out.push(10);
        }
        i += 1;
    }
    proof {
        if out@.len() == 0 {
            assert(sinks(t@, o@, g@));
            assert forall|p: Seq<int>| #[trigger] ring(*m, p) implies exists|k: int| 0 <= k < p.len()
                && ticks_all(*m, #[trigger] p[k]) by {
                if forall|q: int| 0 <= q < p.len() ==> o@[#[trigger] p[q]] { lemma_ring(*m, t@, o@, g@, p, p.len() - 1); }
                let k = choose|q: int| 0 <= q < p.len() && !o@[#[trigger] p[q]];
                assert(budget_inst(*m, p[k]));
            }
        }
    }
}

/// The budgeted bodies with a step no tick pays, one line each, and the recursions; none proves `steps_paid`.
pub fn unpaid(m: &MirCrate, pol: &Policy) -> (r: Vec<u8>)
    ensures r@.len() == 0 ==> steps_paid(*m, *pol),
{
    let t = table(m);
    let lv = ticks(m, &t);
    let a = answers(m, pol);
    let fx = fixed(m, Ghost(*pol), &t, &a);
    let mut out: Vec<u8> = Vec::new();
    let mut w = crate::budget_cover::Seen { ok: Vec::new(), no: Vec::new() };
    let mut o: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant
            o@.len() == i, lv@.len() == m.insts@.len(),
            forall|q: int| 0 <= q < i && !#[trigger] o@[q] ==> !budget_inst(*m, q) || ticks_all(*m, q),
            i <= m.insts@.len(), crate::budget_cover::clean(*m, w.ok@, w.ok@), table_ok(*m, t@), ticks_cert(*m, t@, lv@), fixed_cert(*m, *pol, t@, a@, fx@),
            a@.len() == m.insts@.len(), forall|q: int| 0 <= q < a@.len() && #[trigger] a@[q] ==> answered(*m, *pol, q),
            out@.len() == 0 ==> forall|q: int| 0 <= q < i && #[trigger] budget_inst(*m, q) ==> body_paid(*m, *pol, m.insts@[q].body->Some_0),
        decreases m.insts.len() - i,
    {
        let mut op = false;
        if let Some(b) = &m.insts[i].body {
            if !crate::budget_cover::is_lib(&m.insts[i].krate) && crate::budget_cover::budgeted_x(m, &mut w, b)
                && !crate::budget_cover::is_ghost(m, i) {
                op = lv[i] == 0;
                proof { if lv@[i as int] > 0 { lemma_ticks(*m, t@, lv@, i as int, lv@[i as int] as nat); assert(ticks_all(*m, i as int)); } }
                if let Some(e) = body_err(m, Ghost(*pol), &t, &lv, &a, &fx, i, b) {
                    crate::text::put(&mut out, m.insts[i].name.as_slice());
                    crate::text::put(&mut out, b": ");
                    crate::text::put(&mut out, e.as_slice());
                    out.push(10);
                }
            }
        }
        o.push(op);
        i += 1;
    }
    rings(m, &t, &o, &mut out);
    out
}

} // verus!
