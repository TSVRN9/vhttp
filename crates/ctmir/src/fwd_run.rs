//! The forwarder check's text and its run over the adapters' dumps (`fwd_pipeline`, proved to be `fwd::forwards`).
use crate::fwd::*;
use crate::fwd_x::behaviour;
use crate::json::{bytes_eq, parse};
#[cfg(verus_keep_ghost)]
use crate::json::{digits, print, Json};
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
use crate::look::{x_alloc_mem, x_inst_body};
use crate::mir::MirCrate;
use crate::pipeline::cat;
use crate::policy::{split_exec, starts_pub};
#[cfg(verus_keep_ghost)]
use crate::policy::{split, starts};
#[cfg(verus_keep_ghost)]
use crate::rel::views;
use crate::schema::decode;
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
#[cfg(verus_keep_ghost)]
use crate::sem::inst_body;
#[cfg(verus_keep_ghost)]
use crate::taint::dumps_are;
use crate::text::{copy, dec, put};
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the text

fn x_hexd(n: u8) -> (r: u8)
    requires n < 16,
    ensures r == hexd(n),
{
    if n < 10 { 48 + n } else { 87 + n }
}

fn put_lit(m: &MirCrate, id: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + lit_text(*m, id),
{
    let ghost o = out@;
    let a = match x_alloc_mem(m, id) { Some(a) => a, None => { proof { assert(o + lit_text(*m, id) =~= o); } return; } };
    let mut i: usize = 0;
    proof { assert(o + quoted(a.bytes@.subrange(0, 0)) =~= o); }
    while i < a.bytes.len()
        invariant i <= a.bytes@.len(), out@ == o + quoted(a.bytes@.subrange(0, i as int)),
        decreases a.bytes.len() - i,
    {
        let ghost q = a.bytes@.subrange(0, i as int);
        match a.bytes[i] {
            Some(b) => if 32 <= b && b < 127 && b != 34 && b != 92 { out.push(b); } else {
                out.push(92); out.push(120); out.push(x_hexd(b / 16)); out.push(x_hexd(b % 16));
            },
            None => { out.push(92); out.push(63); },
        }
        i += 1;
        proof {
            let q2 = a.bytes@.subrange(0, i as int);
            assert(q2.drop_last() =~= q);
            assert(out@ =~= o + quoted(q2));
        }
    }
    proof { assert(a.bytes@.subrange(0, a.bytes@.len() as int) =~= a.bytes@); }
}

fn put_dec(n: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + digits(n as nat),
{
    let d = dec(n as u64);
    put(out, d.as_slice());
}

fn put_inst(m: &MirCrate, i: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + inst_name(*m, i),
{
    if i < m.insts.len() { put(out, m.insts[i].name.as_slice()); } else { proof { assert(out@ + inst_name(*m, i) =~= out@); } }
}

fn put_adt(m: &MirCrate, a: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + adt_name(*m, a),
{
    if a < m.adts.len() { put(out, m.adts[a].name.as_slice()); } else { proof { assert(out@ + adt_name(*m, a) =~= out@); } }
}

fn ity(it: &CTy) -> (r: &'static [u8])
    ensures r@ == ity_text(*it),
{
    match it {
        CTy::U8 => b"u8", CTy::U16 => b"u16", CTy::U32 => b"u32", CTy::U64 => b"u64",
        CTy::U128 => b"u128", CTy::Usize => b"usize", CTy::I8 => b"i8", CTy::I16 => b"i16",
        CTy::I32 => b"i32", CTy::I64 => b"i64", CTy::I128 => b"i128", CTy::Isize => b"isize",
        CTy::Bool => b"bool",
    }
}

/// `pre`, `b`, `post`.
fn put_in(m: &MirCrate, pre: &[u8], b: &Term, post: &[u8], out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (pre@ + term_text(*m, *b) + post@),
    decreases b, 2nat,
{
    let ghost o = out@;
    put(out, pre);
    put_term(m, b, out);
    put(out, post);
    proof { assert(out@ =~= o + (pre@ + term_text(*m, *b) + post@)); }
}

/// `pre`, `q`, a space, `b`.
fn put_at(m: &MirCrate, pre: &[u8], q: usize, b: &Term, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (pre@ + digits(q as nat) + b" "@ + term_text(*m, *b)),
    decreases b, 2nat,
{
    let ghost o = out@;
    put(out, pre);
    put_dec(q, out);
    put(out, b" ");
    put_term(m, b, out);
    proof { assert(out@ =~= o + (pre@ + digits(q as nat) + b" "@ + term_text(*m, *b))); }
}

/// `pre`, `b`, `mid`, `n`, `post`.
fn put_part(m: &MirCrate, pre: &[u8], b: &Term, mid: &[u8], n: usize, post: &[u8], out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (pre@ + term_text(*m, *b) + mid@ + digits(n as nat) + post@),
    decreases b, 2nat,
{
    let ghost o = out@;
    put(out, pre);
    put_term(m, b, out);
    put(out, mid);
    put_dec(n, out);
    put(out, post);
    proof { assert(out@ =~= o + (pre@ + term_text(*m, *b) + mid@ + digits(n as nat) + post@)); }
}

fn put_list(m: &MirCrate, pre: &[u8], ts: &Terms, post: &[u8], out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (pre@ + terms_text(*m, *ts) + post@),
    decreases ts, 1nat,
{
    let ghost o = out@;
    put(out, pre);
    put_terms(m, ts, out);
    put(out, post);
    proof { assert(out@ =~= o + (pre@ + terms_text(*m, *ts) + post@)); }
}

/// The terms with no term in them.
fn put_leaf(m: &MirCrate, t: &Term, out: &mut Vec<u8>)
    requires t is Par || t is Res || t is Kept || t is Num || t is Two || t is Lit || t is Fn || t is Unit,
    ensures final(out)@ == old(out)@ + term_text(*m, *t),
{
    let ghost o = out@;
    match t {
        Term::Par(j) => { put(out, b"p"); put_dec(*j, out); },
        Term::Res(j) => { put(out, b"r"); put_dec(*j, out); },
        Term::Kept(q, k) => { put(out, b"#"); put_dec(*q, out); put(out, b"@r"); put_dec(*k, out); },
        Term::Num(w, v) => { let d = dec(*v); put(out, d.as_slice()); put(out, b":"); put_dec(*w, out); },
        Term::Two(x, y) => { let d = dec(*x); let e = dec(*y); put(out, d.as_slice()); put(out, b"+"); put(out, e.as_slice()); put(out, b":16"); },
        Term::Lit(id) => { put(out, b"&\""); put_lit(m, *id, out); put(out, b"\""); },
        Term::Fn(i) => { put(out, b"fn "); put_inst(m, *i, out); },
        Term::Unit(a) => { put_adt(m, *a, out); },
        _ => {},
    }
    proof { assert(out@ =~= o + term_text(*m, *t)); }
}

fn put_adt_term(m: &MirCrate, a: usize, v: usize, ts: &Terms, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (adt_name(*m, a) + b"#"@ + digits(v as nat) + b"("@ + terms_text(*m, *ts) + b")"@),
    decreases ts, 1nat,
{
    let ghost o = out@;
    put_adt(m, a, out);
    put(out, b"#");
    put_dec(v, out);
    put(out, b"(");
    put_terms(m, ts, out);
    put(out, b")");
    proof { assert(out@ =~= o + (adt_name(*m, a) + b"#"@ + digits(v as nat) + b"("@ + terms_text(*m, *ts) + b")"@)); }
}

/// A conversion.
fn put_conv(m: &MirCrate, t: &Term, out: &mut Vec<u8>)
    requires t is Conv,
    ensures final(out)@ == old(out)@ + term_text(*m, *t),
    decreases t, 0nat,
{
    let ghost o = out@;
    if let Term::Conv(b, f, it) = t {
        put_in(m, b"(", b, b": ", out);
        put(out, ity(f));
        put(out, b" as ");
        put(out, ity(it));
        put(out, b")");
        proof { assert(out@ =~= o + term_text(*m, *t)); }
    }
}

/// The terms of two terms.
fn put_pair(m: &MirCrate, t: &Term, out: &mut Vec<u8>)
    requires t is Eq || t is And,
    ensures final(out)@ == old(out)@ + term_text(*m, *t),
    decreases t, 0nat,
{
    let ghost o = out@;
    match t {
        Term::Eq(a, b) => {
            put_in(m, b"eq(", a, b", ", out);
            put_in(m, b"", b, b")", out);
            proof { assert(out@ =~= o + term_text(*m, *t)); }
        },
        Term::And(a, b) => {
            put_in(m, b"and(", a, b", ", out);
            put_in(m, b"", b, b")", out);
            proof { assert(out@ =~= o + term_text(*m, *t)); }
        },
        _ => {},
    }
}

fn put_term(m: &MirCrate, t: &Term, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + term_text(*m, *t),
    decreases t, 1nat,
{
    let ghost o = out@;
    let ghost tt = term_text(*m, *t);
    match t {
        Term::Par(_) | Term::Res(_) | Term::Kept(_, _) | Term::Num(_, _) | Term::Two(_, _) | Term::Lit(_) | Term::Fn(_) | Term::Unit(_) => put_leaf(m, t, out),
        Term::Tuple(ts) => put_list(m, b"(", ts, b")", out),
        Term::Array(ts) => put_list(m, b"[", ts, b"]", out),
        Term::Adt(a, v, ts) => put_adt_term(m, *a, *v, ts, out),
        Term::Fld(b, i) => { put_part(m, b"", b, b".", *i, b"", out); proof { lemma_ends(term_text(*m, **b) + b"."@ + digits(*i as nat)); assert(b""@ + term_text(*m, **b) =~= term_text(*m, **b)); } },
        Term::As(b, v) => put_part(m, b"(", b, b" as #", *v, b")", out),
        Term::Elem(b, i) => { put_part(m, b"", b, b"[", *i, b"]", out); proof { assert(b""@ + term_text(*m, **b) =~= term_text(*m, **b)); } },
        Term::Star(b) => put_in(m, b"(*", b, b")", out),
        Term::Ref(b) => { put_in(m, b"&", b, b"", out); proof { lemma_ends(b"&"@ + term_text(*m, **b)); } },
        Term::Mut(b) => { put_in(m, b"&mut ", b, b"", out); proof { lemma_ends(b"&mut "@ + term_text(*m, **b)); } },
        Term::MutAt(q, b) => put_at(m, b"&mut#", *q, b, out),
        Term::RawAt(q, b) => put_at(m, b"&raw#", *q, b, out),
        Term::RawMutAt(q, b) => put_at(m, b"&raw mut#", *q, b, out),
        Term::Cast(b) => put_in(m, b"cast(", b, b")", out),
        Term::Tag(b) => put_in(m, b"tag(", b, b")", out),
        Term::Meta(b) => put_in(m, b"len(", b, b")", out),
        Term::Conv(_, _, _) => put_conv(m, t, out),
        Term::Eq(_, _) | Term::And(_, _) => put_pair(m, t, out),
    }
}

/// An empty end adds nothing.
proof fn lemma_ends(s: Seq<u8>)
    ensures s + b""@ == s,
{
    assert(s + b""@ =~= s);
}

fn put_terms(m: &MirCrate, ts: &Terms, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + terms_text(*m, *ts),
    decreases ts, 0nat,
{
    let ghost o = out@;
    match ts {
        Terms::Nil => {},
        Terms::Cons(t, r) => {
            put_term(m, t, out);
            match &**r { Terms::Nil => {}, _ => { put(out, b", "); put_terms(m, r, out); } }
        },
    }
    proof { assert(out@ =~= o + terms_text(*m, *ts)); }
}

fn put_act(m: &MirCrate, a: &Act, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + act_text(*m, *a),
{
    let ghost o = out@;
    match a {
        Act::Call(i, ts) => { put_inst(m, *i, out); put_list(m, b"(", ts, b")", out); },
        Act::Drop(t) => { put(out, b"drop "); put_term(m, t, out); },
    }
    proof { assert(out@ =~= o + act_text(*m, *a)); }
}

fn put_pad(d: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + pad(d as nat),
{
    let ghost o = out@;
    let mut i: usize = 0;
    while i < d
        invariant i <= d, out@ == o + pad(i as nat),
        decreases d - i,
    {
        out.push(32);
        i += 1;
        proof { assert(out@ =~= o + pad(i as nat)); }
    }
    proof { assert(out@ =~= o + pad(d as nat)); }
}

/// A `Do`'s line.
fn put_step(m: &MirCrate, a: &Act, n: usize, d: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (pad(d as nat) + bind_text(*a, n as nat) + act_text(*m, *a) + b"\n"@),
{
    let ghost o = out@;
    put_pad(d, out);
    match a { Act::Call(_, _) => { put(out, b"r"); put_dec(n, out); put(out, b" = "); }, Act::Drop(_) => {} }
    proof { assert(out@ =~= o + (pad(d as nat) + bind_text(*a, n as nat))); }
    put_act(m, a, out);
    put(out, b"\n");
    proof { assert(out@ =~= o + (pad(d as nat) + bind_text(*a, n as nat) + act_text(*m, *a) + b"\n"@)); }
}

/// The trees with no tree in them.
fn put_end(m: &MirCrate, t: &Tree, Ghost(n): Ghost<nat>, d: usize, out: &mut Vec<u8>)
    requires t is Stop || t is Return || t is Never,
    ensures final(out)@ == old(out)@ + tree_text(*m, *t, n, d as nat),
{
    let ghost o = out@;
    put_pad(d, out);
    match t {
        Tree::Stop(a) => { put_act(m, a, out); put(out, b" never returns\n"); },
        Tree::Return(None) => { put(out, b"return\n"); },
        Tree::Return(Some(x)) => { put_in(m, b"return ", x, b"\n", out); },
        _ => { put(out, b"unreachable\n"); },
    }
    proof { assert(out@ =~= o + tree_text(*m, *t, n, d as nat)); }
}

/// A `Match`'s line.
fn put_match(m: &MirCrate, x: &Term, d: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (pad(d as nat) + b"match "@ + term_text(*m, *x) + b"\n"@),
{
    let ghost o = out@;
    put_pad(d, out);
    put_in(m, b"match ", x, b"\n", out);
    proof { assert(out@ =~= o + (pad(d as nat) + b"match "@ + term_text(*m, *x) + b"\n"@)); }
}

/// A case's line.
fn put_value(v: u64, d: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (pad(d as nat) + digits(v as nat) + b"\n"@),
{
    let ghost o = out@;
    put_pad(d, out);
    let x = dec(v);
    put(out, x.as_slice());
    put(out, b"\n");
    proof { assert(out@ =~= o + (pad(d as nat) + digits(v as nat) + b"\n"@)); }
}

fn put_else(d: usize, out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + (pad(d as nat) + b"else\n"@),
{
    let ghost o = out@;
    put_pad(d, out);
    put(out, b"else\n");
    proof { assert(out@ =~= o + (pad(d as nat) + b"else\n"@)); }
}

proof fn lemma_assoc(o: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    ensures (o + a) + b == o + (a + b),
{
    assert((o + a) + b =~= o + (a + b));
}

/// Depth and call count are bounded only to keep the numbers in range: `false` when a tree is past them.
fn put_tree(m: &MirCrate, t: &Tree, n: usize, d: usize, out: &mut Vec<u8>) -> (r: bool)
    ensures r ==> final(out)@ == old(out)@ + tree_text(*m, *t, n as nat, d as nat),
    decreases t,
{
    if n > 1_000_000 || d > 1_000_000 { return false; }
    let ghost o = out@;
    match t {
        Tree::Do(a, t2) => {
            put_step(m, a, n, d, out);
            if !put_tree(m, t2, n + 1, d, out) { return false; }
            proof {
                lemma_assoc(o, pad(d as nat) + bind_text(*a, n as nat) + act_text(*m, *a) + b"\n"@, tree_text(*m, **t2, n as nat + 1, d as nat));
            }
        },
        Tree::Match(x, cs) => {
            put_match(m, x, d, out);
            if !put_cases(m, cs, n, d + 1, out) { return false; }
            proof { lemma_assoc(o, pad(d as nat) + b"match "@ + term_text(*m, **x) + b"\n"@, cases_text(*m, **cs, n as nat, d as nat + 1)); }
        },
        _ => put_end(m, t, Ghost(n as nat), d, out),
    }
    true
}

fn put_cases(m: &MirCrate, cs: &Cases, n: usize, d: usize, out: &mut Vec<u8>) -> (r: bool)
    ensures r ==> final(out)@ == old(out)@ + cases_text(*m, *cs, n as nat, d as nat),
    decreases cs,
{
    if d > 1_000_000 { return false; }
    let ghost o = out@;
    match cs {
        Cases::Else(t) => {
            put_else(d, out);
            if !put_tree(m, t, n, d + 1, out) { return false; }
            proof { lemma_assoc(o, pad(d as nat) + b"else\n"@, tree_text(*m, **t, n as nat, d as nat + 1)); }
        },
        Cases::Case(v, t, r) => {
            put_value(*v, d, out);
            if !put_tree(m, t, n, d + 1, out) { return false; }
            let ghost l = pad(d as nat) + digits(*v as nat) + b"\n"@;
            let ghost u = tree_text(*m, **t, n as nat, d as nat + 1);
            proof { lemma_assoc(o, l, u); }
            if !put_cases(m, r, n, d, out) { return false; }
            proof { lemma_assoc(o, l + u, cases_text(*m, **r, n as nat, d as nat)); }
        },
    }
    true
}

fn put_section(m: &MirCrate, i: usize, t: &Tree, out: &mut Vec<u8>) -> (r: bool)
    ensures r ==> final(out)@ == old(out)@ + section(*m, i as nat, *t),
{
    let ghost o = out@;
    put(out, b"fn ");
    put_inst(m, i, out);
    put(out, b"\n");
    if !put_tree(m, t, 0, 1, out) { return false; }
    proof { assert(out@ =~= o + section(*m, i as nat, *t)); }
    true
}

// ------------------------------------------------------------------ the dumps

fn load(dumps: &Vec<Vec<u8>>) -> (r: Result<Vec<MirCrate>, Vec<u8>>)
    ensures r matches Ok(ms) ==> dumps_are(views(dumps@), ms@),
{
    let mut ms: Vec<MirCrate> = Vec::new();
    let mut y: usize = 0;
    while y < dumps.len()
        invariant y <= dumps@.len(), dumps_are(views(dumps@).subrange(0, y as int), ms@),
        decreases dumps.len() - y,
    {
        let j = match parse(dumps[y].as_slice()) { Some(j) => j, None => return Err(cat(b"fwd: a dump is not JSON in the dump's subset", b"")) };
        let m = match decode(j) { Some(m) => m, None => return Err(cat(b"fwd: a dump does not decode as a MIR crate", b"")) };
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

/// `todo` holds instance `i` of dump `y`.
pub open spec fn listed(todo: Seq<(usize, usize)>, y: int, i: int) -> bool {
    exists|x: int| 0 <= x < todo.len() && (#[trigger] todo[x]).0 == y && todo[x].1 == i
}

/// Instance `i` of dump `y` is the crate's own and has a body.
pub open spec fn bodied(ms: Seq<MirCrate>, y: int, i: int) -> bool {
    0 <= y < ms.len() && 0 <= i < ms[y].insts@.len() && own(ms, y, i) && inst_body(ms[y], i as nat) is Some
}

proof fn lemma_listed_push(t: Seq<(usize, usize)>, e: (usize, usize))
    ensures listed(t.push(e), e.0 as int, e.1 as int),
        forall|y: int, i: int| #[trigger] listed(t, y, i) ==> listed(t.push(e), y, i),
{
    let u = t.push(e);
    assert(u[t.len() as int] == e);
    assert forall|y: int, i: int| #[trigger] listed(t, y, i) implies listed(u, y, i) by {
        let x = choose|x: int| 0 <= x < t.len() && (#[trigger] t[x]).0 == y && t[x].1 == i;
        assert(u[x] == t[x]);
    }
}

fn is_own(ms: &Vec<MirCrate>, y: usize, i: usize) -> (r: bool)
    requires y < ms@.len(), i < ms@[y as int].insts@.len(),
    ensures r == own(ms@, y as int, i as int),
{
    bytes_eq(ms[y].insts[i].krate.as_slice(), ms[y].crate_name.as_slice())
}

/// Every instance that needs a section.
fn todo_of(ms: &Vec<MirCrate>) -> (r: Vec<(usize, usize)>)
    ensures forall|x: int| 0 <= x < r@.len() ==> bodied(ms@, (#[trigger] r@[x]).0 as int, r@[x].1 as int),
        forall|y: int, i: int| #[trigger] bodied(ms@, y, i) ==> listed(r@, y, i),
{
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(),
            forall|x: int| 0 <= x < r@.len() ==> bodied(ms@, (#[trigger] r@[x]).0 as int, r@[x].1 as int),
            forall|z: int, i: int| z < y && #[trigger] bodied(ms@, z, i) ==> listed(r@, z, i),
        decreases ms.len() - y,
    {
        let mut i: usize = 0;
        while i < ms[y].insts.len()
            invariant y < ms@.len(), i <= ms@[y as int].insts@.len(),
                forall|x: int| 0 <= x < r@.len() ==> bodied(ms@, (#[trigger] r@[x]).0 as int, r@[x].1 as int),
                forall|z: int, k: int| (z < y || (z == y && k < i)) && #[trigger] bodied(ms@, z, k) ==> listed(r@, z, k),
            decreases ms@[y as int].insts@.len() - i,
        {
            if is_own(ms, y, i) && x_inst_body(&ms[y], i).is_some() {
                let ghost r0 = r@;
                r.push((y, i));
                proof {
                    lemma_listed_push(r0, (y, i));
                    assert forall|x: int| 0 <= x < r@.len() implies bodied(ms@, (#[trigger] r@[x]).0 as int, r@[x].1 as int) by {
                        if x < r0.len() { assert(r@[x] == r0[x]); }
                    }
                }
            }
            i += 1;
        }
        y += 1;
    }
    r
}

/// `a` before `b`, bytewise.
fn less(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    let mut i: usize = 0;
    while i < a.len() && i < b.len()
        invariant i <= a@.len(), i <= b@.len(),
        decreases a.len() - i,
    {
        if a[i] != b[i] { return a[i] < b[i]; }
        i += 1;
    }
    a.len() < b.len()
}

/// Among the instances without a section yet, one of the first name (so the text does not follow the dump's order).
fn pick(ms: &Vec<MirCrate>, todo: &Vec<(usize, usize)>, done: &Vec<bool>) -> (r: Option<usize>)
    requires done@.len() == todo@.len(), forall|x: int| 0 <= x < todo@.len() ==> bodied(ms@, (#[trigger] todo@[x]).0 as int, todo@[x].1 as int),
    ensures match r { Some(x) => x < todo@.len(), None => forall|x: int| 0 <= x < todo@.len() ==> #[trigger] done@[x] },
{
    let mut r: Option<usize> = None;
    let mut x: usize = 0;
    while x < todo.len()
        invariant x <= todo@.len(), done@.len() == todo@.len(),
            forall|x: int| 0 <= x < todo@.len() ==> bodied(ms@, (#[trigger] todo@[x]).0 as int, todo@[x].1 as int),
            match r { Some(k) => k < todo@.len(), None => forall|k: int| 0 <= k < x ==> #[trigger] done@[k] },
        decreases todo.len() - x,
    {
        if !done[x] {
            let (y, i) = todo[x];
            proof { assert(bodied(ms@, todo@[x as int].0 as int, todo@[x as int].1 as int)); }
            let first = match r {
                None => true,
                Some(k) => {
                    let (y2, i2) = todo[k];
                    proof { assert(bodied(ms@, todo@[k as int].0 as int, todo@[k as int].1 as int)); }
                    less(&ms[y].insts[i].name, &ms[y2].insts[i2].name)
                },
            };
            if first { r = Some(x); }
        }
        x += 1;
    }
    r
}

/// `ss`, as the pairs `at`.
pub open spec fn at_of(ss: Seq<Sec>, at: Seq<(usize, usize)>) -> bool {
    ss.len() == at.len() && forall|x: int| 0 <= x < ss.len() ==> (#[trigger] ss[x]).y == at[x].0 && ss[x].i == at[x].1
}

pub open spec fn secs_ok(ms: Seq<MirCrate>, ss: Seq<Sec>) -> bool {
    forall|x: int| 0 <= x < ss.len() ==> 0 <= (#[trigger] ss[x]).y < ms.len() && behaves(ms[ss[x].y], ss[x].i, ss[x].t)
}

fn blocked(m: &MirCrate, i: usize, e: Option<usize>) -> Vec<u8> {
    let mut t = cat(b"fwd: a body the forwarding model does not read (ctmir::fwd), at ", b"");
    match e { Some(bb) => { put(&mut t, b"bb"); put_dec(bb, &mut t); }, None => put(&mut t, b"what a panic reaches") }
    put(&mut t, b": ");
    put_inst(m, i, &mut t);
    t
}

/// The report: a section for each of `todo`, by name.
fn sections(ms: &Vec<MirCrate>, todo: &Vec<(usize, usize)>) -> (r: Result<(Vec<u8>, Vec<(usize, usize)>, Ghost<Seq<Sec>>), Vec<u8>>)
    requires forall|x: int| 0 <= x < todo@.len() ==> bodied(ms@, (#[trigger] todo@[x]).0 as int, todo@[x].1 as int),
    ensures r matches Ok((out, at, ss)) ==> out@ == secs_text(ms@, ss@) && at_of(ss@, at@) && secs_ok(ms@, ss@)
        && (forall|x: int| 0 <= x < at@.len() ==> bodied(ms@, (#[trigger] at@[x]).0 as int, at@[x].1 as int))
        && forall|x: int| 0 <= x < todo@.len() ==> listed(at@, (#[trigger] todo@[x]).0 as int, todo@[x].1 as int),
{
    let mut out: Vec<u8> = Vec::new();
    let mut at: Vec<(usize, usize)> = Vec::new();
    let ghost mut ss: Seq<Sec> = seq![];
    let mut done: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < todo.len()
        invariant k <= todo@.len(), done@.len() == k, forall|x: int| 0 <= x < k ==> !#[trigger] done@[x],
        decreases todo.len() - k,
    { done.push(false); k += 1; }
    let mut k: usize = 0;
    while k <= todo.len()
        invariant done@.len() == todo@.len(),
            forall|x: int| 0 <= x < todo@.len() ==> bodied(ms@, (#[trigger] todo@[x]).0 as int, todo@[x].1 as int),
            out@ == secs_text(ms@, ss), at_of(ss, at@), secs_ok(ms@, ss),
            forall|x: int| 0 <= x < at@.len() ==> bodied(ms@, (#[trigger] at@[x]).0 as int, at@[x].1 as int),
            forall|x: int| 0 <= x < todo@.len() && #[trigger] done@[x] ==> listed(at@, todo@[x].0 as int, todo@[x].1 as int),
        decreases todo@.len() + 1 - k,
    {
        let x = match pick(ms, todo, &done) {
            Some(x) => x,
            None => {
                proof { assert forall|x: int| 0 <= x < todo@.len() implies listed(at@, (#[trigger] todo@[x]).0 as int, todo@[x].1 as int) by { assert(done@[x]); } }
                return Ok((out, at, Ghost(ss)));
            },
        };
        let (y, i) = todo[x];
        proof { assert(bodied(ms@, todo@[x as int].0 as int, todo@[x as int].1 as int)); }
        let b = match x_inst_body(&ms[y], i) { Some(b) => b, None => { return Err(blocked(&ms[y], i, None)); } };
        let t = match behaviour(&ms[y], Ghost(i as nat), b) { Ok(t) => t, Err(e) => { return Err(blocked(&ms[y], i, e)); } };
        if !put_section(&ms[y], i, &t, &mut out) { return Err(blocked(&ms[y], i, None)); }
        let ghost (s0, a0, d0) = (ss, at@, done@);
        at.push((y, i));
        done.set(x, true);
        proof {
            ss = s0.push(Sec { y: y as int, i: i as nat, t });
            assert(ss.drop_last() =~= s0);
            assert forall|z: int| 0 <= z < at@.len() implies bodied(ms@, (#[trigger] at@[z]).0 as int, at@[z].1 as int) by { if z < a0.len() { assert(at@[z] == a0[z]); } }
            lemma_listed_push(a0, (y, i));
            assert forall|z: int| 0 <= z < todo@.len() && #[trigger] done@[z] implies listed(at@, todo@[z].0 as int, todo@[z].1 as int) by {
                if z != x { assert(d0[z]); }
            }
        }
        if k == todo.len() { break; }
        k += 1;
    }
    Err(cat(b"fwd: sections do not end", b""))
}

// ------------------------------------------------------------------ coverage

fn x_has_sec(ms: &Vec<MirCrate>, at: &Vec<(usize, usize)>, Ghost(ss): Ghost<Seq<Sec>>, k: &Vec<u8>) -> (r: bool)
    requires at_of(ss, at@), forall|x: int| 0 <= x < at@.len() ==> bodied(ms@, (#[trigger] at@[x]).0 as int, at@[x].1 as int),
    ensures r ==> has_sec(ms@, ss, k@),
{
    let mut x: usize = 0;
    while x < at.len()
        invariant x <= at@.len(), at_of(ss, at@), forall|x: int| 0 <= x < at@.len() ==> bodied(ms@, (#[trigger] at@[x]).0 as int, at@[x].1 as int),
        decreases at.len() - x,
    {
        let (y, i) = at[x];
        proof { assert(bodied(ms@, at@[x as int].0 as int, at@[x as int].1 as int)); }
        if bytes_eq(ms[y].insts[i].key.as_slice(), k.as_slice()) {
            proof { assert(ss[x as int].y == y && ss[x as int].i == i); }
            return true;
        }
        x += 1;
    }
    false
}

/// Dump `y` hides no fn: its items have sections, and so have its own instances whose body it does not hold.
fn no_gap(ms: &Vec<MirCrate>, at: &Vec<(usize, usize)>, Ghost(ss): Ghost<Seq<Sec>>, y: usize) -> (r: Result<(), Vec<u8>>)
    requires y < ms@.len(), at_of(ss, at@), forall|x: int| 0 <= x < at@.len() ==> bodied(ms@, (#[trigger] at@[x]).0 as int, at@[x].1 as int),
    ensures r is Ok ==> {
        &&& forall|i: int| 0 <= i < ms@[y as int].insts@.len() && #[trigger] own(ms@, y as int, i) && inst_body(ms@[y as int], i as nat) is None
            ==> has_sec(ms@, ss, ms@[y as int].insts@[i].key@)
        &&& forall|k: int| 0 <= k < ms@[y as int].items@.len() ==> has_sec(ms@, ss, (#[trigger] ms@[y as int].items@[k]).name@)
    },
{
    let m = &ms[y];
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant i <= m.insts@.len(), y < ms@.len(), *m == ms@[y as int], at_of(ss, at@),
            forall|x: int| 0 <= x < at@.len() ==> bodied(ms@, (#[trigger] at@[x]).0 as int, at@[x].1 as int),
            forall|k: int| 0 <= k < i && #[trigger] own(ms@, y as int, k) && inst_body(*m, k as nat) is None ==> has_sec(ms@, ss, m.insts@[k].key@),
        decreases m.insts.len() - i,
    {
        if is_own(ms, y, i) && x_inst_body(m, i).is_none() && !x_has_sec(ms, at, Ghost(ss), &m.insts[i].key) {
            return Err(cat(b"fwd: no dump holds the body of ", m.insts[i].name.as_slice()));
        }
        i += 1;
    }
    let mut k: usize = 0;
    while k < m.items.len()
        invariant k <= m.items@.len(), y < ms@.len(), *m == ms@[y as int], at_of(ss, at@),
            forall|x: int| 0 <= x < at@.len() ==> bodied(ms@, (#[trigger] at@[x]).0 as int, at@[x].1 as int),
            forall|j: int| 0 <= j < k ==> has_sec(ms@, ss, (#[trigger] m.items@[j]).name@),
        decreases m.items.len() - k,
    {
        if !x_has_sec(ms, at, Ghost(ss), &m.items[k].name) {
            return Err(cat(b"fwd: no dump holds the body of ", m.items[k].name.as_slice()));
        }
        k += 1;
    }
    Ok(())
}

// ------------------------------------------------------------------ the reviewed file

fn x_bare(ls: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures views(r@) == bare(views(ls@)),
{
    let ghost v = views(ls@);
    let mut r: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    proof { assert(views(r@) =~= bare(v.subrange(0, 0))); }
    while i < ls.len()
        invariant i <= ls@.len(), v == views(ls@), views(r@) == bare(v.subrange(0, i as int)),
        decreases ls.len() - i,
    {
        let ghost r0 = views(r@);
        proof { assert(v[i as int] == ls@[i as int]@); assert(v.subrange(0, i + 1).drop_last() =~= v.subrange(0, i as int)); }
        if !starts_pub(&ls[i], b"#") { r.push(copy(&ls[i])); proof { assert(views(r@) =~= r0 + seq![v[i as int]]); } }
        else { proof { assert(r0 + Seq::<Seq<u8>>::empty() =~= r0); } }
        i += 1;
    }
    proof { assert(v.subrange(0, v.len() as int) =~= v); }
    r
}

fn same(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>) -> (r: bool)
    ensures r ==> views(a@) == views(b@),
{
    if a.len() != b.len() { return false; }
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a@.len(), a@.len() == b@.len(), forall|k: int| 0 <= k < i ==> (#[trigger] a@[k])@ == b@[k]@,
        decreases a.len() - i,
    {
        if !bytes_eq(a[i].as_slice(), b[i].as_slice()) { return false; }
        i += 1;
    }
    proof { assert(views(a@) =~= views(b@)); }
    true
}

/// **The forwarder check.** `Ok((report, ok))`, `ok` when the report is the reviewed file; `Err` when a dump does not
/// parse, a body is outside the model or a fn has no section.
pub fn fwd_pipeline(dumps: &Vec<Vec<u8>>, pin: &[u8]) -> (r: Result<(Vec<u8>, bool), Vec<u8>>)
    ensures r matches Ok((out, ok)) ==> forwards(views(dumps@), pin@, out@, ok),
{
    let ms = load(dumps)?;
    let todo = todo_of(&ms);
    let (out, at, Ghost(ss)) = sections(&ms, &todo)?;
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), at_of(ss, at@), forall|x: int| 0 <= x < at@.len() ==> bodied(ms@, (#[trigger] at@[x]).0 as int, at@[x].1 as int),
            forall|z: int, i: int| 0 <= z < y && 0 <= i < ms@[z].insts@.len() && #[trigger] own(ms@, z, i) && inst_body(ms@[z], i as nat) is None
                ==> has_sec(ms@, ss, ms@[z].insts@[i].key@),
            forall|z: int, k: int| 0 <= z < y && 0 <= k < ms@[z].items@.len() ==> has_sec(ms@, ss, (#[trigger] ms@[z].items@[k]).name@),
        decreases ms.len() - y,
    {
        no_gap(&ms, &at, Ghost(ss), y)?;
        y += 1;
    }
    let ok = same(&x_bare(&split_exec(pin, 10u8)), &split_exec(out.as_slice(), 10u8));
    proof {
        assert forall|y: int, i: int| 0 <= y < ms@.len() && 0 <= i < ms@[y].insts@.len() && #[trigger] own(ms@, y, i) && inst_body(ms@[y], i as nat) is Some
            implies exists|x: int| 0 <= x < ss.len() && (#[trigger] ss[x]).y == y && ss[x].i == i by {
            assert(bodied(ms@, y, i));
            let x = choose|x: int| 0 <= x < todo@.len() && (#[trigger] todo@[x]).0 == y && todo@[x].1 == i;
            let z = choose|z: int| 0 <= z < at@.len() && (#[trigger] at@[z]).0 == todo@[x].0 && at@[z].1 == todo@[x].1;
            assert(ss[z].y == y && ss[z].i == i);
        }
        assert(covered(ms@, ss));
        assert(fwd_wit(views(dumps@), out@, ms@, ss));
    }
    Ok((out, ok))
}

} // verus!
