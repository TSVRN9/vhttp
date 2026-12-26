//! Which fns of the shipped build ask the allocator for memory (row mem-ask-sites). A call or a drop in a
//! workspace fn is a **site** when what it runs may reach the allocator through code of other crates (std, vstd, vest). Each site is
//! a line of tools/ct-driver/expected-asks.txt, `ask <blocks> <fn> -> <callee>`, and each such line is a site: `asks_sound`.
//!
//! It reads the MIR rustc compiled, so an alias, a derived `Clone`, a growing `push` or a `Default` hides nothing, unlike a check of the
//! text (crates/textgate, asks.rs). It fails closed: a call the dump does not resolve is a site, and a fn of another crate
//! without a body asks, unless the file has a line `quiet <fn>` for it. Those lines are for review: std's panics, `dealloc`, libc.
//! It says who asks, not how much, nor that a report stands beside it.
#[cfg(verus_keep_ghost)]
use crate::claim::{dump_name, lines_of};
use crate::claim::{dump_name_x, ND};
use crate::json::{bytes_eq, parse};
#[cfg(verus_keep_ghost)]
use crate::json::{digits, print, Json};
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
use crate::look::*;
use crate::taint_x::x_tplace_ty;
use crate::mir::*;
use crate::pipeline::cat;
use crate::policy::{has_exec, split_exec, starts_pub};
#[cfg(verus_keep_ghost)]
use crate::policy::{has, starts};
#[cfg(verus_keep_ghost)]
use crate::rel::views;
use crate::schema::decode;
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
#[cfg(verus_keep_ghost)]
use crate::sem::{callee_of, drop_row, inst_body, inst_idx};
#[cfg(verus_keep_ghost)]
use crate::taint::{dumps_are, tplace_ty};
use crate::text::{dec, put};
use vstd::prelude::*;

verus! {

/// Where a block's terminator goes besides the fn's own blocks: nowhere, somewhere the dump does not say, or instance `At`.
pub enum To { Free, Open, At(usize) }

/// Crate `k` is one of the workspace's.
pub open spec fn ours(k: Seq<u8>) -> bool { exists|i: int| 1 <= i < ND && k == #[trigger] dump_name(i) }

pub open spec fn to_inst(m: MirCrate, id: InstanceDef) -> To {
    match inst_idx(m, id) { Some(j) => To::At(j as usize), None => To::Open }
}

pub open spec fn to(m: MirCrate, b: Body, t: TerminatorKind) -> To {
    match t {
        TerminatorKind::Call { func, .. } => match callee_of(m, func) { Some((j, _)) => To::At(j as usize), None => To::Open },
        TerminatorKind::Drop { place, .. } => match tplace_ty(m, b, place) {
            Some(ty) => match drop_row(m, ty) { Some(r) => if r.empty { To::Free } else { to_inst(m, r.glue) }, None => To::Open },
            None => To::Open,
        },
        TerminatorKind::InlineAsm { .. } => To::Open,
        TerminatorKind::Unknown(_) => To::Open,
        _ => To::Free,
    }
}

/// Block `k` of instance `i`.
pub open spec fn has_block(m: MirCrate, i: int, k: int) -> bool {
    0 <= i < m.insts@.len() && inst_body(m, i as nat) is Some && 0 <= k < inst_body(m, i as nat)->Some_0.blocks@.len()
}

pub open spec fn to_at(m: MirCrate, i: int, k: int) -> To {
    let b = inst_body(m, i as nat)->Some_0;
    to(m, b, b.blocks@[k].terminator.kind)
}

/// The file's `quiet` line for `key`.
pub open spec fn quiet(pin: Seq<Seq<u8>>, key: Seq<u8>) -> bool { pin.contains(b"quiet "@ + key) }

/// Instance `j`, of another crate, has no body to read and is not known to leave the allocator alone. An intrinsic does.
pub open spec fn blind(m: MirCrate, pin: Seq<Seq<u8>>, j: int) -> bool {
    inst_body(m, j as nat) is None && !(m.insts@[j].kind is Intrinsic) && !(m.insts@[j].kind is Item && quiet(pin, m.insts@[j].key@))
}

/// Instance `j` may reach the allocator in at most `n` calls, all through other crates. (A workspace fn's own sites count for it.)
pub open spec fn reaches(m: MirCrate, pin: Seq<Seq<u8>>, j: int, n: nat) -> bool
    decreases n,
{
    0 <= j < m.insts@.len() && !ours(m.insts@[j].krate@) && {
        ||| blind(m, pin, j)
        ||| exists|k: int| #[trigger] has_block(m, j, k) && match to_at(m, j, k) {
            To::Free => false,
            To::Open => true,
            To::At(g) => n > 0 && reaches(m, pin, g as int, (n - 1) as nat),
        }
    }
}

/// `a` marks what a terminator goes to.
pub open spec fn hot(a: Seq<bool>, t: To) -> bool {
    match t { To::Free => false, To::Open => true, To::At(g) => g >= a.len() || a[g as int] }
}

/// `a` marks every instance that may reach the allocator (`lemma_marks`).
pub open spec fn marks(m: MirCrate, pin: Seq<Seq<u8>>, a: Seq<bool>) -> bool {
    &&& a.len() == m.insts@.len()
    &&& forall|j: int| 0 <= j < a.len() && !ours(#[trigger] m.insts@[j].krate@) && blind(m, pin, j) ==> a[j]
    &&& forall|j: int, k: int| #[trigger] has_block(m, j, k) && !ours(m.insts@[j].krate@) && hot(a, to_at(m, j, k)) ==> a[j]
}

pub proof fn lemma_marks(m: MirCrate, pin: Seq<Seq<u8>>, a: Seq<bool>, j: int, n: nat)
    requires marks(m, pin, a), reaches(m, pin, j, n),
    ensures a[j],
    decreases n,
{
    if !blind(m, pin, j) {
        let k = choose|k: int| #[trigger] has_block(m, j, k) && match to_at(m, j, k) {
            To::Free => false,
            To::Open => true,
            To::At(g) => n > 0 && reaches(m, pin, g as int, (n - 1) as nat),
        };
        if let To::At(g) = to_at(m, j, k) { lemma_marks(m, pin, a, g as int, (n - 1) as nat); }
        assert(hot(a, to_at(m, j, k)));
    }
}

/// Block `k` of workspace fn `i` may ask the allocator.
pub open spec fn site(m: MirCrate, a: Seq<bool>, i: int, k: int) -> bool {
    has_block(m, i, k) && ours(m.insts@[i].krate@) && hot(a, to_at(m, i, k))
}

/// `<fn> -> <callee>`, `?` when the dump does not say which.
pub open spec fn pair(m: MirCrate, i: int, t: To) -> Seq<u8> {
    m.insts@[i].key@ + b" -> "@ + match t { To::At(g) => m.insts@[g as int].key@, _ => b"?"@ }
}

/// How many of the blocks `0..n` of `i` are sites of the text `p`.
pub open spec fn times(m: MirCrate, a: Seq<bool>, i: int, p: Seq<u8>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else { times(m, a, i, p, n - 1) + if hot(a, to_at(m, i, n - 1)) && pair(m, i, to_at(m, i, n - 1)) == p { 1nat } else { 0 } }
}

pub open spec fn ask_line(m: MirCrate, a: Seq<bool>, i: int, k: int) -> Seq<u8> {
    let p = pair(m, i, to_at(m, i, k));
    b"ask "@ + digits(times(m, a, i, p, inst_body(m, i as nat)->Some_0.blocks@.len() as int)) + b" "@ + p
}

/// Some dump has the body of `x`, whose own dump has none: a fn of another workspace crate.
pub open spec fn held(ms: Seq<MirCrate>, x: Inst) -> bool {
    x.kind is Item && exists|y: int, i: int| 0 <= y < ms.len() && #[trigger] has_body(ms[y], i) && ms[y].insts@[i].key@ == x.key@
}

pub open spec fn has_body(m: MirCrate, i: int) -> bool { 0 <= i < m.insts@.len() && inst_body(m, i as nat) is Some }

/// Some site of the dumps has the line `l`.
pub open spec fn is_ask(ms: Seq<MirCrate>, aa: Seq<Seq<bool>>, l: Seq<u8>) -> bool {
    exists|y: int, i: int, k: int| 0 <= y < ms.len() && #[trigger] site(ms[y], aa[y], i, k) && ask_line(ms[y], aa[y], i, k) == l
}

/// Every site of dump `y` is pinned, and it holds the body of each workspace fn, or another dump does.
pub open spec fn dump_ok(ms: Seq<MirCrate>, pin: Seq<Seq<u8>>, y: int, a: Seq<bool>) -> bool {
    &&& marks(ms[y], pin, a)
    &&& forall|i: int, k: int| #[trigger] site(ms[y], a, i, k) ==> pin.contains(ask_line(ms[y], a, i, k))
    &&& forall|i: int| 0 <= i < ms[y].insts@.len() && ours(#[trigger] ms[y].insts@[i].krate@) && inst_body(ms[y], i as nat) is None
        ==> held(ms, ms[y].insts@[i])
}

pub open spec fn asks_wit(dumps: Seq<Seq<u8>>, pin: Seq<Seq<u8>>, ms: Seq<MirCrate>, aa: Seq<Seq<bool>>) -> bool {
    &&& dumps_are(dumps, ms) && aa.len() == ms.len()
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] dump_ok(ms, pin, y, aa[y])
    &&& forall|z: int| 0 <= z < pin.len() && starts(#[trigger] pin[z], b"ask "@) ==> is_ask(ms, aa, pin[z])
}

/// **The claim**, of the dumps and the pin file: its `ask` lines are the sites.
pub open spec fn asks_sound(dumps: Seq<Seq<u8>>, file: Seq<u8>) -> bool {
    exists|ms: Seq<MirCrate>, aa: Seq<Seq<bool>>| #[trigger] asks_wit(dumps, lines_of(file), ms, aa)
}

/// Terminator `t` runs something that may reach the allocator through other crates, or the dump does not say what.
pub open spec fn may_ask(m: MirCrate, pin: Seq<Seq<u8>>, t: To) -> bool {
    match t { To::Free => false, To::Open => true, To::At(g) => exists|n: nat| reaches(m, pin, g as int, n) }
}

pub open spec fn told_wit(dumps: Seq<Seq<u8>>, pin: Seq<Seq<u8>>, ms: Seq<MirCrate>, aa: Seq<Seq<bool>>) -> bool {
    &&& dumps_are(dumps, ms) && ms.len() == aa.len()
    &&& forall|y: int, i: int, k: int| 0 <= y < ms.len() && #[trigger] has_block(ms[y], i, k) && ours(ms[y].insts@[i].krate@)
        && may_ask(ms[y], pin, to_at(ms[y], i, k)) ==> pin.contains(ask_line(ms[y], aa[y], i, k))
}

/// What the claim gives a reader: a workspace fn whose block runs something that reaches the allocator has a line.
pub open spec fn asks_told(dumps: Seq<Seq<u8>>, file: Seq<u8>) -> bool {
    exists|ms: Seq<MirCrate>, aa: Seq<Seq<bool>>| #[trigger] told_wit(dumps, lines_of(file), ms, aa)
}

pub proof fn theorem_asks(dumps: Seq<Seq<u8>>, file: Seq<u8>)
    requires asks_sound(dumps, file),
    ensures asks_told(dumps, file),
{
    let pin = lines_of(file);
    let (ms, aa) = choose|ms: Seq<MirCrate>, aa: Seq<Seq<bool>>| #[trigger] asks_wit(dumps, pin, ms, aa);
    assert forall|y: int, i: int, k: int| 0 <= y < ms.len() && #[trigger] has_block(ms[y], i, k) && ours(ms[y].insts@[i].krate@)
        && may_ask(ms[y], pin, to_at(ms[y], i, k)) implies pin.contains(ask_line(ms[y], aa[y], i, k)) by {
        assert(dump_ok(ms, pin, y, aa[y]));
        if let To::At(g) = to_at(ms[y], i, k) {
            let n = choose|n: nat| reaches(ms[y], pin, g as int, n);
            lemma_marks(ms[y], pin, aa[y], g as int, n);
        }
        assert(site(ms[y], aa[y], i, k));
    }
    assert(told_wit(dumps, pin, ms, aa));
}

// ------------------------------------------------------------------ exec

fn two(a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    ensures r@ == a@ + b@,
{
    let mut l: Vec<u8> = Vec::new();
    put(&mut l, a);
    put(&mut l, b);
    proof { assert(l@ =~= a@ + b@); }
    l
}

fn ours_x(k: &Vec<u8>) -> (r: bool)
    ensures r == ours(k@),
{
    let mut i: usize = 1;
    while i < ND
        invariant 1 <= i <= ND, forall|j: int| 1 <= j < i ==> k@ != #[trigger] dump_name(j),
        decreases ND - i,
    {
        if bytes_eq(k.as_slice(), dump_name_x(i)) { return true; }
        i += 1;
    }
    false
}

fn to_x(m: &MirCrate, b: &Body, t: &TerminatorKind) -> (r: To)
    ensures r == to(*m, *b, *t),
{
    match t {
        TerminatorKind::Call { func, .. } => match x_callee_of(m, func) { Some((j, _)) => To::At(j), None => To::Open },
        TerminatorKind::Drop { place, .. } => match x_tplace_ty(m, b, place) {
            Some(ty) => match x_drop_row(m, ty) {
                Some(r) => if r.empty { To::Free } else { match x_inst_idx(m, r.glue) { Some(j) => To::At(j), None => To::Open } },
                None => To::Open,
            },
            None => To::Open,
        },
        TerminatorKind::InlineAsm { .. } => To::Open,
        TerminatorKind::Unknown(_) => To::Open,
        _ => To::Free,
    }
}

/// What the check looks up once for each instance.
struct Row { ours: bool, blind: bool, body: bool, to: Vec<To> }

spec fn row_ok(m: MirCrate, pin: Seq<Seq<u8>>, i: int, r: Row) -> bool {
    &&& r.ours == ours(m.insts@[i].krate@) && r.blind == blind(m, pin, i) && r.body == (inst_body(m, i as nat) is Some)
    &&& r.to@.len() == if r.body { inst_body(m, i as nat)->Some_0.blocks@.len() } else { 0 }
    &&& forall|k: int| 0 <= k < r.to@.len() ==> #[trigger] r.to@[k] == to_at(m, i, k)
}

spec fn rows_ok(m: MirCrate, pin: Seq<Seq<u8>>, rs: Seq<Row>) -> bool {
    rs.len() == m.insts@.len() && forall|i: int| 0 <= i < rs.len() ==> row_ok(m, pin, i, #[trigger] rs[i])
}

fn row(m: &MirCrate, pin: &Vec<Vec<u8>>, i: usize) -> (r: Row)
    requires i < m.insts@.len(),
    ensures row_ok(*m, views(pin@), i as int, r),
{
    let x = &m.insts[i];
    let mut to: Vec<To> = Vec::new();
    let ours = ours_x(&x.krate);
    match x_inst_body(m, i) {
        Some(b) => {
            let mut k: usize = 0;
            while k < b.blocks.len()
                invariant k <= b.blocks@.len(), to@.len() == k, inst_body(*m, i as nat) == Some(*b),
                    forall|h: int| 0 <= h < k ==> #[trigger] to@[h] == to_at(*m, i as int, h),
                decreases b.blocks.len() - k,
            {
                to.push(to_x(m, b, &b.blocks[k].terminator.kind));
                k += 1;
            }
            Row { ours, blind: false, body: true, to }
        },
        None => {
            let q = two(b"quiet ", x.key.as_slice());
            let known = has_exec(pin, q.as_slice());
            proof { lemma_has(pin@, q@); }
            let blind = !matches!(x.kind, InstanceKind::Intrinsic) && !(matches!(x.kind, InstanceKind::Item) && known);
            Row { ours, blind, body: false, to }
        },
    }
}

proof fn lemma_has(v: Seq<Vec<u8>>, k: Seq<u8>)
    ensures has(v, k) == views(v).contains(k),
{
    if has(v, k) { let i = choose|i: int| 0 <= i < v.len() && (#[trigger] v[i])@ == k; assert(views(v)[i] == k); }
    if views(v).contains(k) { let i = choose|i: int| 0 <= i < v.len() && views(v)[i] == k; assert(v[i]@ == k); }
}

fn hot_x(a: &Vec<bool>, t: &To) -> (r: bool)
    ensures r == hot(a@, *t),
{
    match t { To::Free => false, To::Open => true, To::At(g) => *g >= a.len() || a[*g] }
}

/// Marks `i` if something it runs is marked; whether it had to.
fn mark(r: &Row, a: &mut Vec<bool>, i: usize) -> (moved: bool)
    requires i < old(a)@.len(),
    ensures final(a)@.len() == old(a)@.len(),
        !moved ==> final(a)@ == old(a)@ && (!r.ours ==> (r.blind ==> final(a)@[i as int])
            && forall|k: int| 0 <= k < r.to@.len() && hot(final(a)@, #[trigger] r.to@[k]) ==> final(a)@[i as int]),
{
    if r.ours || a[i] { return false; }
    let mut h = r.blind;
    let mut k: usize = 0;
    while k < r.to.len() && !h
        invariant k <= r.to@.len(), r.blind ==> h, !h ==> forall|j: int| 0 <= j < k ==> !hot(a@, #[trigger] r.to@[j]),
        decreases r.to.len() - k,
    {
        h = hot_x(a, &r.to[k]);
        k += 1;
    }
    if h { a.set(i, true); }
    h
}

/// The least marks; `Err` if they do not settle in one round for each instance, which cannot be.
fn marks_x(m: &MirCrate, Ghost(pin): Ghost<Seq<Seq<u8>>>, rs: &Vec<Row>) -> (r: Result<Vec<bool>, Vec<u8>>)
    requires rows_ok(*m, pin, rs@),
    ensures r matches Ok(a) ==> marks(*m, pin, a@),
{
    let mut a: Vec<bool> = Vec::new();
    while a.len() < rs.len()
        invariant a@.len() <= rs@.len(),
        decreases rs.len() - a.len(),
    { a.push(false); }
    let mut n: usize = 0;
    while n <= rs.len()
        invariant a@.len() == rs@.len(), rows_ok(*m, pin, rs@),
        decreases rs@.len() + 1 - n,
    {
        let mut moved = false;
        let ghost a0 = a@;
        let mut i: usize = rs.len();
        while i > 0
            invariant i <= rs@.len(), a@.len() == rs@.len(), rows_ok(*m, pin, rs@), !moved ==> a@ == a0,
                !moved ==> forall|j: int| i <= j < rs@.len() && !(#[trigger] rs@[j]).ours ==> (rs@[j].blind ==> a@[j])
                    && forall|k: int| 0 <= k < rs@[j].to@.len() && hot(a@, #[trigger] rs@[j].to@[k]) ==> a@[j],
            decreases i,
        {
            i -= 1;
            if mark(&rs[i], &mut a, i) { moved = true; }
        }
        if !moved {
            proof {
                assert forall|j: int| 0 <= j < a@.len() && !ours(#[trigger] m.insts@[j].krate@) && blind(*m, pin, j) implies a@[j] by {
                    assert(row_ok(*m, pin, j, rs@[j]));
                }
                assert forall|j: int, k: int| #[trigger] has_block(*m, j, k) && !ours(m.insts@[j].krate@) && hot(a@, to_at(*m, j, k)) implies a@[j] by {
                    assert(row_ok(*m, pin, j, rs@[j]));
                    assert(rs@[j].to@[k] == to_at(*m, j, k));
                }
            }
            return Ok(a);
        }
        if n == rs.len() { break; }
        n += 1;
    }
    Err(cat(b"asks: the marks do not settle", b""))
}

fn pair_x(m: &MirCrate, i: usize, t: &To) -> (r: Vec<u8>)
    requires i < m.insts@.len(), t matches To::At(g) ==> g < m.insts@.len(),
    ensures r@ == pair(*m, i as int, *t),
{
    let mut l = two(m.insts[i].key.as_slice(), b" -> ");
    match t { To::At(g) => put(&mut l, m.insts[*g].key.as_slice()), _ => put(&mut l, b"?") }
    proof { assert(l@ =~= pair(*m, i as int, *t)); }
    l
}

proof fn lemma_at(m: MirCrate, i: int, k: int)
    requires has_block(m, i, k), to_at(m, i, k) is At, m.insts@.len() <= usize::MAX,
    ensures to_at(m, i, k)->At_0 < m.insts@.len(),
{
    broadcast use lemma_find_spec;
}

fn times_x(m: &MirCrate, Ghost(pin): Ghost<Seq<Seq<u8>>>, r: &Row, a: &Vec<bool>, i: usize, p: &Vec<u8>) -> (n: usize)
    requires i < m.insts@.len(), row_ok(*m, pin, i as int, *r), r.body,
    ensures n == times(*m, a@, i as int, p@, inst_body(*m, i as nat)->Some_0.blocks@.len() as int),
{
    let _len = m.insts.len();
    let mut n: usize = 0;
    let mut k: usize = 0;
    while k < r.to.len()
        invariant _len == m.insts@.len(), n <= k <= r.to@.len(), i < m.insts@.len(), row_ok(*m, pin, i as int, *r), r.body, n == times(*m, a@, i as int, p@, k as int),
        decreases r.to.len() - k,
    {
        proof { assert(r.to@[k as int] == to_at(*m, i as int, k as int)); assert(has_block(*m, i as int, k as int)); }
        if hot_x(a, &r.to[k]) {
            proof { if r.to@[k as int] is At { lemma_at(*m, i as int, k as int); } }
            let q = pair_x(m, i, &r.to[k]);
            if bytes_eq(q.as_slice(), p.as_slice()) { n += 1; }
        }
        k += 1;
    }
    n
}

/// Report lines: each is some site's.
spec fn lines_ok(ms: Seq<MirCrate>, aa: Seq<Seq<bool>>, ls: Seq<Vec<u8>>) -> bool {
    forall|z: int| 0 <= z < ls.len() ==> is_ask(ms, aa, (#[trigger] ls[z])@)
}

/// The lines of fn `i` of dump `y`, those not yet in `ls`.
fn fn_lines(ms: &Vec<MirCrate>, Ghost(aa): Ghost<Seq<Seq<bool>>>, Ghost(pin): Ghost<Seq<Seq<u8>>>, y: usize, i: usize, r: &Row, a: &Vec<bool>, ls: &mut Vec<Vec<u8>>)
    requires y < ms@.len(), i < ms@[y as int].insts@.len(), row_ok(ms@[y as int], pin, i as int, *r), r.ours, aa.len() == ms@.len(), aa[y as int] == a@,
        lines_ok(ms@, aa, old(ls)@),
    ensures lines_ok(ms@, aa, final(ls)@), old(ls)@.is_prefix_of(final(ls)@),
        forall|k: int| #[trigger] site(ms@[y as int], a@, i as int, k) ==> views(final(ls)@).contains(ask_line(ms@[y as int], a@, i as int, k)),
{
    let m = &ms[y];
    let ghost l0 = ls@;
    let _len = m.insts.len();
    let mut k: usize = 0;
    while k < r.to.len()
        invariant _len == m.insts@.len(), k <= r.to@.len(), y < ms@.len(), *m == ms@[y as int], i < m.insts@.len(), row_ok(*m, pin, i as int, *r), r.ours, aa.len() == ms@.len(),
            aa[y as int] == a@, lines_ok(ms@, aa, ls@), l0.is_prefix_of(ls@),
            forall|h: int| 0 <= h < k && #[trigger] site(*m, a@, i as int, h) ==> views(ls@).contains(ask_line(*m, a@, i as int, h)),
        decreases r.to.len() - k,
    {
        proof { assert(r.to@[k as int] == to_at(*m, i as int, k as int)); }
        if hot_x(a, &r.to[k]) {
            proof { assert(has_block(*m, i as int, k as int)); if r.to@[k as int] is At { lemma_at(*m, i as int, k as int); } }
            let p = pair_x(m, i, &r.to[k]);
            let n = dec(times_x(m, Ghost(pin), r, a, i, &p) as u64);
            let mut l = two(b"ask ", n.as_slice());
            put(&mut l, b" ");
            put(&mut l, p.as_slice());
            proof {
                assert(l@ =~= ask_line(*m, a@, i as int, k as int));
                assert(site(ms@[y as int], aa[y as int], i as int, k as int));
                lemma_has(ls@, l@);
            }
            let ghost o = ls@;
            if !has_exec(ls, l.as_slice()) {
                ls.push(l);
                proof {
                    assert(views(ls@)[o.len() as int] == ask_line(*m, a@, i as int, k as int));
                    assert forall|x: Seq<u8>| #[trigger] views(o).contains(x) implies views(ls@).contains(x) by {
                        let z = choose|z: int| 0 <= z < o.len() && views(o)[z] == x;
                        assert(views(ls@)[z] == x);
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|h: int| #[trigger] site(*m, a@, i as int, h) implies views(ls@).contains(ask_line(*m, a@, i as int, h)) by {}
    }
}

/// `held`, looked up.
fn held_x(ms: &Vec<MirCrate>, x: &Inst) -> (r: bool)
    ensures r ==> held(ms@, *x),
{
    if !matches!(x.kind, InstanceKind::Item) { return false; }
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), x.kind is Item,
        decreases ms.len() - y,
    {
        let m = &ms[y];
        let mut i: usize = 0;
        while i < m.insts.len()
            invariant y < ms@.len(), *m == ms@[y as int], i <= m.insts@.len(), x.kind is Item,
            decreases m.insts.len() - i,
        {
            if m.insts[i].def == x.def || bytes_eq(m.insts[i].key.as_slice(), x.key.as_slice()) {
                if x_inst_body(m, i).is_some() && bytes_eq(m.insts[i].key.as_slice(), x.key.as_slice()) {
                    proof { assert(has_body(ms@[y as int], i as int)); }
                    return true;
                }
            }
            i += 1;
        }
        y += 1;
    }
    false
}

fn decode_all(dumps: &Vec<Vec<u8>>) -> (r: Result<Vec<MirCrate>, Vec<u8>>)
    ensures r matches Ok(ms) ==> dumps_are(views(dumps@), ms@),
{
    let mut ms: Vec<MirCrate> = Vec::new();
    let mut y: usize = 0;
    while y < dumps.len()
        invariant y <= dumps@.len(), dumps_are(views(dumps@).subrange(0, y as int), ms@),
        decreases dumps.len() - y,
    {
        let j = match parse(dumps[y].as_slice()) { Some(j) => j, None => return Err(cat(b"asks: a dump is not JSON in the dump's subset", b"")) };
        let m = match decode(j) { Some(m) => m, None => return Err(cat(b"asks: a dump does not decode as a MIR crate", b"")) };
        let ghost o = ms@;
        ms.push(m);
        proof {
            let v = views(dumps@).subrange(0, y + 1);
            assert(v.len() == ms@.len());
            assert forall|x: int| 0 <= x < ms@.len() implies exists|j: Json| print(j) == #[trigger] v[x]
                && (forall|j2: Json| #[trigger] print(j2) == v[x] ==> jeq(j2, j)) && decode_crate(j, ms@[x])
                && crate::schema_fun::dump_crate(v[x], ms@[x]) by {
                if x < o.len() {
                    assert(v[x] == views(dumps@).subrange(0, y as int)[x]);
                    assert(ms@[x] == o[x]);
                } else {
                    assert(v[x] == dumps@[y as int]@);
                    assert forall|j2: Json| #[trigger] print(j2) == v[x] implies jeq(j2, j) by {
                        crate::json_inj::theorem_print_injective(j2, j);
                    }
                    crate::schema_fun::lemma_dump_crate(j, m);
                }
            }
        }
        y += 1;
    }
    proof { assert(views(dumps@).subrange(0, dumps@.len() as int) =~= views(dumps@)); }
    Ok(ms)
}

spec fn found(m: MirCrate, a: Seq<bool>, ls: Seq<Vec<u8>>, n: int) -> bool {
    forall|i: int, k: int| i < n && #[trigger] site(m, a, i, k) ==> views(ls).contains(ask_line(m, a, i, k))
}

proof fn lemma_found(m: MirCrate, a: Seq<bool>, o: Seq<Vec<u8>>, ls: Seq<Vec<u8>>, n: int)
    requires found(m, a, o, n), o.is_prefix_of(ls),
    ensures found(m, a, ls, n),
{
    assert forall|i: int, k: int| i < n && #[trigger] site(m, a, i, k) implies views(ls).contains(ask_line(m, a, i, k)) by {
        let x = ask_line(m, a, i, k);
        let z = choose|z: int| 0 <= z < o.len() && views(o)[z] == x;
        assert(ls[z] == o[z]);
        assert(views(ls)[z] == x);
    }
}

fn rows(m: &MirCrate, pin: &Vec<Vec<u8>>) -> (rs: Vec<Row>)
    ensures rows_ok(*m, views(pin@), rs@),
{
    let mut rs: Vec<Row> = Vec::new();
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant i <= m.insts@.len(), rs@.len() == i, forall|j: int| 0 <= j < i ==> row_ok(*m, views(pin@), j, #[trigger] rs@[j]),
        decreases m.insts.len() - i,
    {
        rs.push(row(m, pin, i));
        i += 1;
    }
    rs
}

/// The lines of dump `y`.
fn dump_lines(ms: &Vec<MirCrate>, Ghost(aa): Ghost<Seq<Seq<bool>>>, Ghost(pin): Ghost<Seq<Seq<u8>>>, y: usize, rs: &Vec<Row>, a: &Vec<bool>, ls: &mut Vec<Vec<u8>>)
    -> (r: Result<(), Vec<u8>>)
    requires y < ms@.len(), rows_ok(ms@[y as int], pin, rs@), aa.len() == ms@.len(), aa[y as int] == a@, lines_ok(ms@, aa, old(ls)@),
    ensures lines_ok(ms@, aa, final(ls)@), old(ls)@.is_prefix_of(final(ls)@),
        r is Ok ==> found(ms@[y as int], a@, final(ls)@, rs@.len() as int)
            && forall|i: int| 0 <= i < rs@.len() && ours(#[trigger] ms@[y as int].insts@[i].krate@) && inst_body(ms@[y as int], i as nat) is None
                ==> held(ms@, ms@[y as int].insts@[i]),
{
    let m = &ms[y];
    let ghost l0 = ls@;
    let mut i: usize = 0;
    while i < rs.len()
        invariant l0 == old(ls)@, i <= rs@.len(), y < ms@.len(), *m == ms@[y as int], rows_ok(*m, pin, rs@), aa.len() == ms@.len(), aa[y as int] == a@,
            lines_ok(ms@, aa, ls@), l0.is_prefix_of(ls@), found(*m, a@, ls@, i as int),
            forall|j: int| 0 <= j < i && ours(#[trigger] m.insts@[j].krate@) && inst_body(*m, j as nat) is None ==> held(ms@, m.insts@[j]),
        decreases rs.len() - i,
    {
        proof { assert(row_ok(*m, pin, i as int, rs@[i as int])); }
        if rs[i].ours {
            if !rs[i].body && !held_x(ms, &m.insts[i]) {
                proof { assert(l0.is_prefix_of(ls@)); }
                return Err(cat(b"asks: no dump has the body of ", m.insts[i].key.as_slice()));
            }
            let ghost o = ls@;
            fn_lines(ms, Ghost(aa), Ghost(pin), y, i, &rs[i], a, ls);
            proof {
                assert(l0.is_prefix_of(ls@)) by { assert(l0 =~= o.subrange(0, l0.len() as int)); assert(o =~= ls@.subrange(0, o.len() as int)); assert(l0 =~= ls@.subrange(0, l0.len() as int)); }
                lemma_found(*m, a@, o, ls@, i as int); }
        }
        i += 1;
    }
    Ok(())
}

/// The pin file against the lines found: the first line one has and the other has not.
fn same_x(pin: &Vec<Vec<u8>>, ls: &Vec<Vec<u8>>) -> (r: Result<(), Vec<u8>>)
    ensures r is Ok ==> (forall|z: int| 0 <= z < ls@.len() ==> views(pin@).contains((#[trigger] ls@[z])@))
        && forall|z: int| 0 <= z < pin@.len() && starts((#[trigger] pin@[z])@, b"ask "@) ==> views(ls@).contains(pin@[z]@),
{
    let mut e: Vec<u8> = Vec::new();
    let mut z: usize = 0;
    while z < ls.len()
        invariant z <= ls@.len(), e@.len() == 0 ==> forall|x: int| 0 <= x < z ==> views(pin@).contains((#[trigger] ls@[x])@),
        decreases ls.len() - z,
    {
        proof { lemma_has(pin@, ls@[z as int]@); }
        if !has_exec(pin, ls[z].as_slice()) { put(&mut e, b"\n+ "); put(&mut e, ls[z].as_slice()); }
        z += 1;
    }
    let mut z: usize = 0;
    while z < pin.len()
        invariant z <= pin@.len(), e@.len() == 0 ==> forall|x: int| 0 <= x < ls@.len() ==> views(pin@).contains((#[trigger] ls@[x])@),
            e@.len() == 0 ==> forall|x: int| 0 <= x < z && starts((#[trigger] pin@[x])@, b"ask "@) ==> views(ls@).contains(pin@[x]@),
        decreases pin.len() - z,
    {
        proof { lemma_has(ls@, pin@[z as int]@); }
        if starts_pub(&pin[z], b"ask ") && !has_exec(ls, pin[z].as_slice()) { put(&mut e, b"\n- "); put(&mut e, pin[z].as_slice()); }
        z += 1;
    }
    if e.len() == 0 { Ok(()) } else { Err(cat(b"asks: expected-asks.txt and the fns that ask the allocator differ (+ found, - pinned):", e.as_slice())) }
}

/// **The check.** `Ok` with the number of lines when the file has every site, and nothing else.
pub fn asks_pipeline(dumps: &Vec<Vec<u8>>, file: &Vec<u8>) -> (r: Result<usize, Vec<u8>>)
    ensures r is Ok ==> asks_sound(views(dumps@), file@) && asks_told(views(dumps@), file@),
{
    let pin = split_exec(file.as_slice(), 10u8);
    let ghost pv = views(pin@);
    let ms = decode_all(dumps)?;
    let mut rr: Vec<Vec<Row>> = Vec::new();
    let mut aa: Vec<Vec<bool>> = Vec::new();
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), rr@.len() == y, aa@.len() == y, pv == views(pin@),
            forall|x: int| 0 <= x < y ==> rows_ok(ms@[x], pv, (#[trigger] rr@[x])@), forall|x: int| 0 <= x < y ==> marks(ms@[x], pv, (#[trigger] aa@[x])@),
        decreases ms.len() - y,
    {
        let rs = rows(&ms[y], &pin);
        let a = marks_x(&ms[y], Ghost(pv), &rs)?;
        rr.push(rs);
        aa.push(a);
        y += 1;
    }
    let ghost av = aa@.map_values(|a: Vec<bool>| a@);
    let mut ls: Vec<Vec<u8>> = Vec::new();
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), rr@.len() == ms@.len(), aa@.len() == ms@.len(), av == aa@.map_values(|a: Vec<bool>| a@),
            forall|x: int| 0 <= x < ms@.len() ==> rows_ok(ms@[x], pv, (#[trigger] rr@[x])@),
            lines_ok(ms@, av, ls@), forall|x: int| 0 <= x < y ==> #[trigger] found(ms@[x], av[x], ls@, ms@[x].insts@.len() as int),
            forall|x: int, i: int| 0 <= x < y && 0 <= i < ms@[x].insts@.len() && ours(#[trigger] ms@[x].insts@[i].krate@) && inst_body(ms@[x], i as nat) is None
                ==> held(ms@, ms@[x].insts@[i]),
        decreases ms.len() - y,
    {
        let ghost o = ls@;
        proof { assert(rows_ok(ms@[y as int], pv, rr@[y as int]@)); assert(av[y as int] == aa@[y as int]@); }
        dump_lines(&ms, Ghost(av), Ghost(pv), y, &rr[y], &aa[y], &mut ls)?;
        proof {
            assert forall|x: int| 0 <= x < y + 1 implies #[trigger] found(ms@[x], av[x], ls@, ms@[x].insts@.len() as int) by {
                if x < y { lemma_found(ms@[x], av[x], o, ls@, ms@[x].insts@.len() as int); }
            }
        }
        y += 1;
    }
    same_x(&pin, &ls)?;
    proof {
        assert forall|x: int| 0 <= x < ms@.len() implies #[trigger] dump_ok(ms@, pv, x, av[x]) by {
            assert(marks(ms@[x], pv, aa@[x]@));
            assert forall|i: int, k: int| #[trigger] site(ms@[x], av[x], i, k) implies pv.contains(ask_line(ms@[x], av[x], i, k)) by {
                assert(found(ms@[x], av[x], ls@, ms@[x].insts@.len() as int));
                let z = choose|z: int| 0 <= z < ls@.len() && views(ls@)[z] == ask_line(ms@[x], av[x], i, k);
                assert(ls@[z]@ == ask_line(ms@[x], av[x], i, k));
            }
        }
        assert forall|z: int| 0 <= z < pv.len() && starts(#[trigger] pv[z], b"ask "@) implies is_ask(ms@, av, pv[z]) by {
            assert(pv[z] == pin@[z]@);
            let w = choose|w: int| 0 <= w < ls@.len() && views(ls@)[w] == pv[z];
            assert(ls@[w]@ == pv[z]);
        }
        assert(asks_wit(views(dumps@), lines_of(file@), ms@, av));
        theorem_asks(views(dumps@), file@);
    }
    Ok(ls.len())
}

} // verus!
