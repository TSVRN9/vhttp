//! What of the shipped binary the MIR model holds (`ct-front cover=`). The binary's `main` and every fn a call or a drop
//! in any block of theirs names make a set, unwinding's blocks and std's fns included. For each fn of it, the model has a rule for
//! all its own body does (`modelled`), or there is a line `out <name>: <why>`, and the lines are the reviewed file's
//! (tools/ct-driver/expected-cover.txt).
//!
//! What this does not say:
//! - a fn in the model may call one that is outside; that one has a line. So no line of its own does not mean that `sem` can run
//!   it to the end (`sem::in_subset` is that);
//! - a line's reasons are the translator's words, which nothing proves. A fn that a row of the std model stands for
//!   (`sem::std_model`) is judged by its body like any other, and so mostly has a line;
//! - a call through `dyn` or a fn pointer names no fn. The fn that makes it has a line; the fn it runs may have none. What a
//!   fn without a MIR body, such as an intrinsic or a system call, runs in its turn is not in the dump;
//! - what a failed `assert` runs (std's panic), and what std runs before `main` and after it, are not in the set.
#[allow(unused_imports)]
use crate::boxes::*;
#[cfg(verus_keep_ghost)]
use crate::fwd::bare;
use crate::fwd_run::{same, x_bare};
#[cfg(verus_keep_ghost)]
use crate::json::{print, Json};
use crate::json::{bytes_eq, parse};
use crate::look::*;
use crate::lower::*;
use crate::lower_fn::*;
use crate::mir::*;
use crate::pipeline::{cat, insert_sorted};
#[cfg(verus_keep_ghost)]
use crate::pipeline::read_as;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
use crate::schema::decode;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
use crate::text::{copy, put};
#[cfg(verus_keep_ghost)]
use ctcore::syntax as c;
use vstd::prelude::*;

verus! {

/// The fn a run of the shipped server starts in.
pub open spec fn main_key() -> Seq<u8> { b"os::main"@ }

/// Every instance of the dump, in its order.
pub open spec fn every(m: MirCrate) -> Seq<usize> { Seq::new(m.insts@.len(), |k: int| k as usize) }

/// `r` marks the entry block of `b` and every block a marked one goes on to when nothing panics.
pub open spec fn live(b: Body, r: Seq<bool>) -> bool {
    r.len() == b.blocks@.len() && r.len() > 0 && r[0]
        && forall|x: int| 0 <= x < r.len() && #[trigger] r[x] ==> succs_in(b.blocks@[x].terminator.kind, marks(r))
}

/// `ctmir::sem` has a rule for each statement and terminator a run of fn `i`'s body meets.
pub open spec fn modelled(m: MirCrate, pol: Policy, i: nat) -> bool {
    inst_body(m, i) matches Some(b) && b.spread_arg is None && sig_ok(m, b) && locals_ok(m, b)
        && exists|r: Seq<bool>| #[trigger] live(b, r) && forall|x: int| 0 <= x < r.len() && #[trigger] r[x] ==> block_ok(m, cpol(pol), b, b.blocks@[x])
}

pub open spec fn out_head(m: MirCrate, i: nat) -> Seq<u8> { b"out "@ + m.insts@[i as int].name@ + b": "@ }

/// A line of `ls` names fn `i` as outside.
pub open spec fn told(m: MirCrate, i: nat, ls: Seq<Seq<u8>>) -> bool {
    exists|k: int| 0 <= k < ls.len() && starts(#[trigger] ls[k], out_head(m, i))
}

/// The dump names the fn that `t` calls or drops with, if it does either.
pub open spec fn known(m: MirCrate, b: Body, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Call { func, .. } => callee_of(m, func) is Some,
        TerminatorKind::Drop { place, .. } => place_ty(m, b, place) matches Some(ty) && drop_row(m, ty) matches Some(d)
            && (d.empty || inst_idx(m, d.glue) is Some),
        TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => false,
        _ => true,
    }
}

/// That fn is in `s`.
pub open spec fn met(m: MirCrate, b: Body, t: TerminatorKind, s: Set<nat>) -> bool {
    match t {
        TerminatorKind::Call { func, .. } => callee_of(m, func) matches Some((j, _)) ==> s.contains(j),
        TerminatorKind::Drop { place, .. } => match place_ty(m, b, place) {
            Some(ty) => match drop_row(m, ty) {
                Some(d) => d.empty || (inst_idx(m, d.glue) matches Some(j) ==> s.contains(j)),
                None => true,
            },
            None => true,
        },
        _ => true,
    }
}

pub open spec fn all_known(m: MirCrate, b: Body) -> bool { forall|x: int| 0 <= x < b.blocks@.len() ==> known(m, b, #[trigger] b.blocks@[x].terminator.kind) }

pub open spec fn all_met(m: MirCrate, b: Body, s: Set<nat>) -> bool { forall|x: int| 0 <= x < b.blocks@.len() ==> met(m, b, #[trigger] b.blocks@[x].terminator.kind, s) }

/// Fn `i` has a line, or the model has a rule for all it does and the dump names whatever it calls.
pub open spec fn covered_fn(m: MirCrate, pol: Policy, s: Set<nat>, ls: Seq<Seq<u8>>, i: nat) -> bool {
    &&& i < m.insts@.len() && (told(m, i, ls) || modelled(m, pol, i) && all_known(m, inst_body(m, i)->Some_0))
    &&& inst_body(m, i) matches Some(b) ==> all_met(m, b, s)
}

/// **No fn the dump shows the server calling is left out**: `s` holds `main` and whatever fn a body of it calls or drops with,
/// and each is in the model or named by a line of `ls`.
pub open spec fn covers(m: MirCrate, pol: Policy, s: Set<nat>, ls: Seq<Seq<u8>>) -> bool {
    &&& exists|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key()
    &&& forall|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key() ==> s.contains(i as nat)
    &&& forall|i: nat| #[trigger] s.contains(i) ==> covered_fn(m, pol, s, ls, i)
}

/// **What the check claims** of the binary's dump: report `out` covers it, and is the reviewed file `pin` (its `#` lines
/// aside) when `ok`.
pub open spec fn cover_ok(dump: Seq<u8>, manifests: Seq<Seq<u8>>, pin: Seq<u8>, out: Seq<u8>, ok: bool) -> bool {
    &&& exists|j: Json, m: MirCrate, pol: Policy, s: Set<nat>| print(j) == dump && #[trigger] read_as(dump, j, m)
        && #[trigger] policy_of(manifests, pol) && #[trigger] covers(m, pol, s, split(out, 10u8))
    &&& ok ==> bare(split(pin, 10u8)) == split(out, 10u8)
}

// ------------------------------------------------------------------ the set

/// What the walk holds: `seen` marks the fns met, `todo` lists them, each once.
pub open spec fn walk(m: MirCrate, seen: Seq<bool>, todo: Seq<usize>) -> bool {
    &&& seen.len() == m.insts@.len()
    &&& forall|i: int| 0 <= i < seen.len() && #[trigger] seen[i] ==> todo.contains(i as usize)
    &&& forall|k: int| 0 <= k < todo.len() ==> (#[trigger] todo[k]) < seen.len() && seen[todo[k] as int]
}

/// The walk only grows.
pub open spec fn on(a: Seq<bool>, x: Seq<usize>, b: Seq<bool>, y: Seq<usize>) -> bool {
    &&& a.len() == b.len() && x.len() <= y.len() && y.subrange(0, x.len() as int) == x
    &&& forall|i: int| 0 <= i < a.len() && a[i] ==> #[trigger] b[i]
}

proof fn lemma_marks_on(a: Seq<bool>, b: Seq<bool>)
    requires a.len() == b.len(), forall|i: int| 0 <= i < a.len() && a[i] ==> #[trigger] b[i],
    ensures forall|i: nat| #[trigger] marks(a).contains(i) ==> marks(b).contains(i),
{
    assert forall|i: nat| #[trigger] marks(a).contains(i) implies marks(b).contains(i) by { lemma_marks(a, i); lemma_marks(b, i); }
}

/// Adds fn `j` to the walk.
fn meet(Ghost(m): Ghost<MirCrate>, seen: &mut Vec<bool>, todo: &mut Vec<usize>, j: usize)
    requires walk(m, old(seen)@, old(todo)@), j < m.insts@.len(),
    ensures walk(m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@), marks(final(seen)@).contains(j as nat),
{
    let ghost (a, x) = (seen@, todo@);
    if !seen[j] {
        seen.set(j, true);
        todo.push(j);
        proof {
            assert(todo@.subrange(0, x.len() as int) =~= x);
            assert forall|i: int| 0 <= i < seen@.len() && #[trigger] seen@[i] implies todo@.contains(i as usize) by {
                if i == j { assert(todo@[x.len() as int] == j); } else {
                    assert(a[i]);
                    let k = choose|k: int| 0 <= k < x.len() && x[k] == i as usize;
                    assert(todo@[k] == i as usize);
                }
            }
        }
    } else {
        proof { assert(todo@.subrange(0, x.len() as int) =~= x); }
    }
    proof { lemma_marks(seen@, j as nat); }
}

/// The fn a terminator calls or drops with, met; `known`.
fn meet_term(m: &MirCrate, b: &Body, t: &TerminatorKind, seen: &mut Vec<bool>, todo: &mut Vec<usize>) -> (r: bool)
    requires walk(*m, old(seen)@, old(todo)@),
    ensures walk(*m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@),
        r ==> known(*m, *b, *t), met(*m, *b, *t, marks(final(seen)@)),
{
    proof { assert(todo@.subrange(0, todo@.len() as int) =~= todo@); }
    match t {
        TerminatorKind::Call { func, .. } => {
            let (j, _) = match x_callee_of(m, func) { Some(c) => c, None => return false };
            meet(Ghost(*m), seen, todo, j);
            true
        },
        TerminatorKind::Drop { place, .. } => {
            let ty = match x_place_ty(m, b, place) { Some(ty) => ty, None => return false };
            let d = match x_drop_row(m, ty) { Some(d) => d, None => return false };
            if d.empty { return true; }
            let j = match x_inst_idx(m, d.glue) { Some(j) => j, None => return false };
            meet(Ghost(*m), seen, todo, j);
            true
        },
        TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => false,
        _ => true,
    }
}

proof fn lemma_on_trans(a: Seq<bool>, x: Seq<usize>, b: Seq<bool>, y: Seq<usize>, c: Seq<bool>, z: Seq<usize>)
    requires on(a, x, b, y), on(b, y, c, z),
    ensures on(a, x, c, z),
{
    assert(z.subrange(0, x.len() as int) =~= y.subrange(0, x.len() as int));
    assert forall|i: int| 0 <= i < a.len() && a[i] implies #[trigger] c[i] by { assert(b[i]); }
}

/// Every fn a body names, met; `all_known`.
fn meet_all(m: &MirCrate, b: &Body, seen: &mut Vec<bool>, todo: &mut Vec<usize>) -> (r: bool)
    requires walk(*m, old(seen)@, old(todo)@),
    ensures walk(*m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@),
        r ==> all_known(*m, *b), all_met(*m, *b, marks(final(seen)@)),
{
    proof { assert(todo@.subrange(0, todo@.len() as int) =~= todo@); }
    let mut all = true;
    let mut x: usize = 0;
    while x < b.blocks.len()
        invariant x <= b.blocks@.len(), walk(*m, seen@, todo@), on(old(seen)@, old(todo)@, seen@, todo@),
            forall|y: int| 0 <= y < x ==> met(*m, *b, #[trigger] b.blocks@[y].terminator.kind, marks(seen@)),
            all ==> forall|y: int| 0 <= y < x ==> known(*m, *b, #[trigger] b.blocks@[y].terminator.kind),
        decreases b.blocks.len() - x,
    {
        let ghost (a, z) = (seen@, todo@);
        if !meet_term(m, b, &b.blocks[x].terminator.kind, seen, todo) { all = false; }
        proof { lemma_on_trans(old(seen)@, old(todo)@, a, z, seen@, todo@); lemma_marks_on(a, seen@); }
        x += 1;
    }
    all
}

proof fn lemma_modelled(m: MirCrate, pol: Policy, i: nat, cb: c::Body, r: Seq<bool>)
    requires lowers_body(m, pol, every(m), i, cb, r),
    ensures modelled(m, pol, i),
{
    let b = inst_body(m, i)->Some_0;
    assert forall|x: int| 0 <= x < r.len() && #[trigger] r[x] implies succs_in(b.blocks@[x].terminator.kind, marks(r))
        && block_ok(m, cpol(pol), b, b.blocks@[x]) by {
        assert(block_rel(m, pol, every(m), b, b.locals@.len(), cb.locals@.len(), r, b.blocks@[x], cb.blocks@[x], r[x]));
    }
    assert(live(b, r));
}

// ------------------------------------------------------------------ the lines

fn why(es: &Vec<Reject>, out: &mut Vec<Vec<u8>>) {
    let mut k: usize = 0;
    while k < es.len()
        decreases es.len() - k,
    {
        let t = match &es[k] {
            Reject::Unsupported { what, .. } => copy(what),
            Reject::Unresolved { callee, .. } => cat(b"a call of ", callee.as_slice()),
            Reject::Attr { msg, .. } => copy(msg),
            Reject::Root { msg, .. } => copy(msg),
        };
        insert_sorted(out, t);
        k += 1;
    }
}

/// Fn `i`'s line.
fn line(m: &MirCrate, i: usize, es: &Vec<Reject>) -> (l: Vec<u8>)
    requires i < m.insts@.len(),
{
    let x = &m.insts[i];
    let mut l = cat(b"out ", x.name.as_slice());
    let mut ws: Vec<Vec<u8>> = Vec::new();
    why(es, &mut ws);
    let mut k: usize = 0;
    while k < ws.len()
        decreases ws.len() - k,
    {
        put(&mut l, if k == 0 { b": " } else { b"; " });
        put(&mut l, ws[k].as_slice());
        k += 1;
    }
    l.push(10u8);
    l
}

fn x_told(m: &MirCrate, i: usize, ls: &Vec<Vec<u8>>) -> (r: bool)
    requires i < m.insts@.len(),
    ensures r ==> told(*m, i as nat, views(ls@)),
{
    let x = &m.insts[i];
    let mut h: Vec<u8> = Vec::new();
    put(&mut h, b"out ");
    put(&mut h, x.name.as_slice());
    put(&mut h, b": ");
    proof { assert(h@ =~= out_head(*m, i as nat)); }
    let mut k: usize = 0;
    while k < ls.len()
        invariant h@ == out_head(*m, i as nat),
        decreases ls.len() - k,
    {
        if starts_pub(&ls[k], h.as_slice()) {
            proof { assert(views(ls@)[k as int] == ls@[k as int]@); }
            return true;
        }
        k += 1;
    }
    false
}

/// `every`, built.
fn x_every(m: &MirCrate) -> (r: Vec<usize>)
    ensures r@ == every(*m),
{
    let mut r: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < m.insts.len()
        invariant k <= m.insts@.len(), r@ == Seq::new(k as nat, |i: int| i as usize),
        decreases m.insts.len() - k,
    {
        r.push(k);
        k += 1;
        proof { assert(r@ =~= Seq::new(k as nat, |i: int| i as usize)); }
    }
    proof { assert(r@ =~= every(*m)); }
    r
}

/// The walk's start: the fns of `main_key`.
fn mains(m: &MirCrate) -> (r: (Vec<bool>, Vec<usize>))
    ensures walk(*m, r.0@, r.1@), r.1@.len() > 0 ==> exists|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key(),
        forall|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key() ==> marks(r.0@).contains(i as nat),
{
    let mut seen: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < m.insts.len()
        invariant k <= m.insts@.len(), seen@.len() == k, forall|i: int| 0 <= i < k ==> !#[trigger] seen@[i],
        decreases m.insts.len() - k,
    {
        seen.push(false);
        k += 1;
    }
    let mut todo: Vec<usize> = Vec::new();
    k = 0;
    while k < m.insts.len()
        invariant k <= m.insts@.len(), walk(*m, seen@, todo@),
            todo@.len() > 0 ==> exists|i: int| 0 <= i < m.insts@.len() && (#[trigger] m.insts@[i]).key@ == main_key(),
            forall|i: int| 0 <= i < k && (#[trigger] m.insts@[i]).key@ == main_key() ==> marks(seen@).contains(i as nat),
        decreases m.insts.len() - k,
    {
        if bytes_eq(m.insts[k].key.as_slice(), b"os::main") {
            let ghost a = seen@;
            meet(Ghost(*m), &mut seen, &mut todo, k);
            proof { lemma_marks_on(a, seen@); assert(m.insts@[k as int].key@ == main_key()); }
        }
        k += 1;
    }
    (seen, todo)
}

/// The set and the lines (`covers`), or what stops it.
fn cover(m: &MirCrate, pol: &Policy) -> (r: Result<(Vec<u8>, Ghost<Set<nat>>), Vec<u8>>)
    ensures r matches Ok((out, s)) ==> covers(*m, *pol, s@, split(out@, 10u8)),
{
    let order = x_every(m);
    let (mut seen, mut todo) = mains(m);
    if todo.len() == 0 { return Err(cat(b"cover: no fn os::main", b"")); }
    let ghost start = seen@;
    let mut lines: Vec<Vec<u8>> = Vec::new();
    let mut bad: Vec<usize> = Vec::new();
    let mut w = no_types();
    let mut q: usize = 0;
    // each fn is listed once, so the bound on `q` stops no walk
    while q < todo.len() && q < m.insts.len()
        invariant q <= todo@.len(), order@ == every(*m), walk(*m, seen@, todo@), memo_ok(*m, w), start.len() == seen@.len(),
            forall|i: int| 0 <= i < start.len() && start[i] ==> #[trigger] seen@[i],
            forall|k: int| 0 <= k < bad@.len() ==> (#[trigger] bad@[k]) < m.insts@.len(),
            forall|k: int| 0 <= k < q ==> bad@.contains(#[trigger] todo@[k])
                || modelled(*m, *pol, todo@[k] as nat) && all_known(*m, inst_body(*m, todo@[k] as nat)->Some_0),
            forall|k: int| 0 <= k < q ==> (inst_body(*m, (#[trigger] todo@[k]) as nat) matches Some(b) ==> all_met(*m, b, marks(seen@))),
        decreases m.insts.len() - q,
    {
        let i = todo[q];
        let ghost (a, x, bad0) = (seen@, todo@, bad@);
        let mut es: Vec<Reject> = Vec::new();
        let mut ks = crate::lower_term::no_keys();
        let mut fits = match lower_body(m, pol, &order, &mut ks, i, false, &mut es, &mut w) {
            Some((cb, _info, rr)) => { proof { lemma_modelled(*m, *pol, i as nat, cb, rr@); } true },
            None => false,
        };
        if let Some(b) = x_inst_body(m, i) {
            if !meet_all(m, b, &mut seen, &mut todo) {
                fits = false;
                es.push(Reject::Root { path: copy(&m.insts[i].name), msg: cat(b"a call or drop the dump names no fn for", b"") });
            }
        } else { proof { assert(todo@.subrange(0, x.len() as int) =~= x); } }
        if !fits {
            insert_sorted(&mut lines, line(m, i, &es));
            bad.push(i);
            proof {
                assert(bad@[bad0.len() as int] == i);
                assert forall|k: int| 0 <= k < q && bad0.contains(#[trigger] x[k]) implies bad@.contains(x[k]) by {
                    let z = choose|z: int| 0 <= z < bad0.len() && bad0[z] == x[k];
                    assert(bad@[z] == x[k]);
                }
            }
        }
        proof {
            lemma_marks_on(a, seen@);
            assert forall|k: int| 0 <= k < q implies #[trigger] todo@[k] == x[k] by { assert(todo@.subrange(0, x.len() as int)[k] == x[k]); }
            assert(todo@.subrange(0, x.len() as int)[q as int] == x[q as int]);
            assert forall|k: int| 0 <= k < q + 1 implies (inst_body(*m, (#[trigger] todo@[k]) as nat) matches Some(b) ==> all_met(*m, b, marks(seen@))) by {
                if k < q && inst_body(*m, todo@[k] as nat) is Some { assert(todo@[k] == x[k]); assert(all_met(*m, inst_body(*m, x[k] as nat)->Some_0, marks(a))); }
            }
        }
        q += 1;
    }
    if q < todo.len() { return Err(cat(b"cover: the walk did not end", b"")); }
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < lines.len()
        decreases lines.len() - k,
    {
        put(&mut out, lines[k].as_slice());
        k += 1;
    }
    let ls = split_exec(out.as_slice(), 10u8);
    k = 0;
    while k < bad.len()
        invariant k <= bad@.len(), forall|z: int| 0 <= z < bad@.len() ==> (#[trigger] bad@[z]) < m.insts@.len(),
            forall|z: int| 0 <= z < k ==> told(*m, (#[trigger] bad@[z]) as nat, views(ls@)),
        decreases bad.len() - k,
    {
        if !x_told(m, bad[k], &ls) { return Err(cat(b"cover: a fn name with a newline: ", m.insts[bad[k]].name.as_slice())); }
        k += 1;
    }
    let ghost s = marks(seen@);
    proof {
        lemma_marks_on(start, seen@);
        assert forall|i: nat| #[trigger] s.contains(i) implies covered_fn(*m, *pol, s, split(out@, 10u8), i) by {
            lemma_marks(seen@, i);
            assert(todo@.contains(i as usize));
            let k = choose|k: int| 0 <= k < todo@.len() && todo@[k] == i as usize;
            assert(todo@[k] as nat == i);
        }
    }
    Ok((out, Ghost(s)))
}

/// **The coverage run**: `Ok((report, ok))`, `ok` when the report is the reviewed file.
pub fn cover_pipeline(dump: &[u8], manifests: &Vec<Vec<u8>>, pin: &[u8]) -> (r: Result<(Vec<u8>, bool), Vec<u8>>)
    ensures r matches Ok((out, ok)) ==> cover_ok(dump@, views(manifests@), pin@, out@, ok),
{
    let j = match parse(dump) { Some(j) => j, None => return Err(cat(b"dump: not JSON in the dump's subset", b"")) };
    let ghost jj = j;
    let m = match decode(j) { Some(m) => m, None => return Err(cat(b"dump: does not decode as a MIR crate", b"")) };
    let ghost m0 = m;
    let pol = parse_manifests(manifests)?;
    let m = match crate::unbox::unbox(m) { Some(m) => m, None => return Err(cat(b"dump: no type ()", b"")) };
    proof {
        crate::schema_fun::lemma_dump_crate(jj, m0);
        assert(read_as(dump@, jj, m));
    }
    let (out, Ghost(s)) = cover(&m, &pol)?;
    let ok = same(&x_bare(&split_exec(pin, 10u8)), &split_exec(out.as_slice(), 10u8));
    proof { assert(covers(m, pol, s, split(out@, 10u8))); }
    Ok((out, ok))
}

} // verus!
