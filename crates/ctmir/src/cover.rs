//! What of the shipped binary the MIR model holds (`ct-front cover=`). The binary's `main` and every fn a call or a drop
//! of theirs may run make a set; each fn of it is in the model, its body the source of a core body (`rel::lowers_body`), or
//! has a line `out <name>: <why>`, and the lines are the reviewed file's (tools/ct-driver/expected-cover.txt).
//!
//! What a line does not say: its reasons are the translator's words, which nothing proves. A call the dump does not
//! resolve (through `dyn` or a fn pointer) leads nowhere here; the fn that makes it cannot be in the model, so it has a line.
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

/// Fn `i`'s body is in the model: a core body is its image.
pub open spec fn modelled(m: MirCrate, pol: Policy, i: nat) -> bool {
    exists|cb: c::Body, r: Seq<bool>| #[trigger] lowers_body(m, pol, every(m), i, cb, r)
}

pub open spec fn out_head(m: MirCrate, i: nat) -> Seq<u8> { b"out "@ + fn_path(m, i) + b": "@ }

/// A line of `ls` names fn `i` as outside.
pub open spec fn told(m: MirCrate, i: nat, ls: Seq<Seq<u8>>) -> bool {
    exists|k: int| 0 <= k < ls.len() && starts(#[trigger] ls[k], out_head(m, i))
}

/// `r` marks the entry block of `b` and every block a marked one goes on to.
pub open spec fn live(b: Body, r: Seq<bool>) -> bool {
    r.len() == b.blocks@.len() && r.len() > 0 && r[0]
        && forall|x: int| 0 <= x < r.len() && #[trigger] r[x] ==> succs_in(b.blocks@[x].terminator.kind, marks(r))
}

/// The fns that `b`'s blocks may call, and the drop glue they may run, are in `s`. (A call that does not return, of a fn
/// without a body, is std's panic or abort: the model ends the run there.)
pub open spec fn calls_in(m: MirCrate, pol: Policy, b: Body, s: Set<nat>) -> bool {
    exists|r: Seq<bool>| #[trigger] live(b, r)
        && forall|x: int| 0 <= x < r.len() && #[trigger] r[x] ==> callees_in(m, cpol(pol), b, b.blocks@[x].terminator.kind, s)
}

pub open spec fn covered_fn(m: MirCrate, pol: Policy, s: Set<nat>, ls: Seq<Seq<u8>>, i: nat) -> bool {
    &&& i < m.insts@.len() && (modelled(m, pol, i) || told(m, i, ls))
    &&& inst_body(m, i) matches Some(b) ==> calls_in(m, pol, b, s)
}

/// **Nothing the server runs is left out**: `s` holds `main` and whatever a fn of it calls or drops, and each is in the
/// model or named by a line of `ls`.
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

proof fn lemma_calls_on(m: MirCrate, pol: Policy, b: Body, s: Set<nat>, t: Set<nat>)
    requires calls_in(m, pol, b, s), forall|i: nat| #[trigger] s.contains(i) ==> t.contains(i),
    ensures calls_in(m, pol, b, t),
{
    let r = choose|r: Seq<bool>| #[trigger] live(b, r)
        && forall|x: int| 0 <= x < r.len() && #[trigger] r[x] ==> callees_in(m, cpol(pol), b, b.blocks@[x].terminator.kind, s);
    assert forall|x: int| 0 <= x < r.len() && #[trigger] r[x] implies callees_in(m, cpol(pol), b, b.blocks@[x].terminator.kind, t) by {}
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

/// The fn a terminator calls or drops with, met. False when a drop's glue has no body.
fn meet_term(m: &MirCrate, pol: &Policy, b: &Body, t: &TerminatorKind, seen: &mut Vec<bool>, todo: &mut Vec<usize>) -> (r: bool)
    requires walk(*m, old(seen)@, old(todo)@),
    ensures walk(*m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@),
        r ==> callees_in(*m, cpol(*pol), *b, *t, marks(final(seen)@)),
{
    proof { assert(todo@.subrange(0, todo@.len() as int) =~= todo@); }
    match t {
        TerminatorKind::Call { func, target, .. } => {
            if let Some((j, k)) = x_callee_of(m, func) {
                if j >= m.insts.len() { return false; }
                if x_is_leaf(m, pol, m.insts[j].key.as_slice(), &m.calls[k].args) { return true; }
                if target.is_none() && x_inst_body(m, j).is_none() { return true; }
                meet(Ghost(*m), seen, todo, j);
            }
            true
        },
        TerminatorKind::Drop { place, .. } => {
            if let Some(ty) = x_place_ty(m, b, place) {
                if let Some(d) = x_drop_row(m, ty) {
                    if d.empty || x_vec_flat(m, ty) { return true; }
                    let j = match x_inst_idx(m, d.glue) { Some(j) => j, None => return false };
                    if x_inst_body(m, j).is_none() { return false; }
                    meet(Ghost(*m), seen, todo, j);
                }
            }
            true
        },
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

/// Every fn a body may run, met.
fn meet_all(m: &MirCrate, pol: &Policy, b: &Body, seen: &mut Vec<bool>, todo: &mut Vec<usize>) -> (r: bool)
    requires walk(*m, old(seen)@, old(todo)@),
    ensures walk(*m, final(seen)@, final(todo)@), on(old(seen)@, old(todo)@, final(seen)@, final(todo)@),
        r ==> calls_in(*m, *pol, *b, marks(final(seen)@)),
{
    proof { assert(todo@.subrange(0, todo@.len() as int) =~= todo@); }
    let rs = match reach(b) { Some(rs) => rs, None => return false };
    let mut x: usize = 0;
    while x < b.blocks.len()
        invariant x <= b.blocks@.len(), rs@.len() == b.blocks@.len(), walk(*m, seen@, todo@), on(old(seen)@, old(todo)@, seen@, todo@),
            forall|y: int| 0 <= y < x && #[trigger] rs@[y] ==> callees_in(*m, cpol(*pol), *b, b.blocks@[y].terminator.kind, marks(seen@)),
        decreases b.blocks.len() - x,
    {
        if rs[x] {
            let ghost (a, z) = (seen@, todo@);
            if !meet_term(m, pol, b, &b.blocks[x].terminator.kind, seen, todo) {
                proof { lemma_on_trans(old(seen)@, old(todo)@, a, z, seen@, todo@); }
                return false;
            }
            proof { lemma_on_trans(old(seen)@, old(todo)@, a, z, seen@, todo@); lemma_marks_on(a, seen@); }
        }
        x += 1;
    }
    proof { assert(live(*b, rs@)); }
    true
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
    let mut l = cat(b"out ", if matches!(x.kind, InstanceKind::Shim) { x.name.as_slice() } else { x.key.as_slice() });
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
    if matches!(x.kind, InstanceKind::Shim) { put(&mut h, x.name.as_slice()); } else { put(&mut h, x.key.as_slice()); }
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
            forall|k: int| 0 <= k < q ==> modelled(*m, *pol, (#[trigger] todo@[k]) as nat) || bad@.contains(todo@[k]),
            forall|k: int| 0 <= k < q ==> (inst_body(*m, (#[trigger] todo@[k]) as nat) matches Some(b) ==> calls_in(*m, *pol, b, marks(seen@))),
        decreases m.insts.len() - q,
    {
        let i = todo[q];
        let ghost (a, x, bad0) = (seen@, todo@, bad@);
        let mut es: Vec<Reject> = Vec::new();
        let mut ks = crate::lower_term::no_keys();
        match lower_body(m, pol, &order, &mut ks, i, false, &mut es, &mut w) {
            Some((cb, _info, rr)) => { proof { assert(lowers_body(*m, *pol, every(*m), i as nat, cb, rr@)); } },
            None => {
                insert_sorted(&mut lines, line(m, i, &es));
                bad.push(i);
                proof {
                    assert(bad@[bad0.len() as int] == i);
                    assert forall|k: int| 0 <= k < q && bad0.contains(#[trigger] todo@[k]) implies bad@.contains(todo@[k]) by {
                        let z = choose|z: int| 0 <= z < bad0.len() && bad0[z] == todo@[k];
                        assert(bad@[z] == todo@[k]);
                    }
                }
            },
        }
        if let Some(b) = x_inst_body(m, i) {
            if !meet_all(m, pol, b, &mut seen, &mut todo) {
                return Err(cat(b"cover: a drop whose glue has no body, or a bad block: ", m.insts[i].name.as_slice()));
            }
        } else { proof { assert(todo@.subrange(0, x.len() as int) =~= x); } }
        proof {
            lemma_marks_on(a, seen@);
            assert forall|k: int| 0 <= k < q implies #[trigger] todo@[k] == x[k] by { assert(todo@.subrange(0, x.len() as int)[k] == x[k]); }
            assert(todo@.subrange(0, x.len() as int)[q as int] == x[q as int]);
            assert forall|k: int| 0 <= k < q + 1 implies (inst_body(*m, (#[trigger] todo@[k]) as nat) matches Some(b) ==> calls_in(*m, *pol, b, marks(seen@))) by {
                if k < q && inst_body(*m, todo@[k] as nat) is Some {
                    assert(todo@[k] == x[k]);
                    lemma_calls_on(*m, *pol, inst_body(*m, x[k] as nat)->Some_0, marks(a), marks(seen@));
                }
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
    let m = crate::at::index(m);
    let m = crate::stop::stop(m);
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
