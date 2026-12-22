//! `ty_sub`, the subset's types: `good_boxes` meets its own rule (it is the greatest set that does), and the exec walk,
//! which collects the boxes it meets and then checks each one's contents.
use crate::json::bytes_eq;
use crate::look::{x_adt_row, x_box_elem, x_int_of, x_rigid, x_tfuel, x_vec_elem};
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem::*;
use vstd::prelude::*;

verus! {

/// More boxes, more fuel and more leave for `&mut` keep a type good.
pub proof fn lemma_in_mono2(m: MirCrate, s1: spec_fn(Ty) -> bool, s2: spec_fn(Ty) -> bool, t: Ty, fuel: nat, mut_ok: bool, fuel2: nat, mut2: bool)
    requires forall|u: Ty| #[trigger] s1(u) ==> s2(u), ty_in(m, s1, t, fuel, mut_ok), fuel <= fuel2, mut_ok ==> mut2,
    ensures ty_in(m, s2, t, fuel2, mut2),
    decreases fuel,
{
    let f = (fuel - 1) as nat;
    let g = (fuel2 - 1) as nat;
    match rigid(m, t)->Some_0 {
        RigidTy::Pat(base, _) => lemma_in_mono2(m, s1, s2, base, f, mut_ok, g, mut2),
        RigidTy::Tuple(ts) => {
            assert forall|k: int| 0 <= k < ts@.len() implies ty_in(m, s2, #[trigger] ts@[k], g, mut2) by { lemma_in_mono2(m, s1, s2, ts@[k], f, mut_ok, g, mut2); }
        },
        RigidTy::Array(e, _) => lemma_in_mono2(m, s1, s2, e, f, mut_ok, g, mut2),
        RigidTy::Slice(e) => lemma_in_mono2(m, s1, s2, e, f, mut_ok, g, mut2),
        RigidTy::Ref(_, p, _) => lemma_in_mono2(m, s1, s2, p, f, false, g, false),
        RigidTy::Adt(_, _) => match vec_elem(m, t) {
            Some(e) => lemma_in_mono2(m, s1, s2, e, f, false, g, false),
            None => {
                let a = adt_row(m, t)->Some_0;
                if !a.is_box {
                    assert forall|k: int, i: int| 0 <= k < a.variants@.len() && 0 <= i < a.variants@[k].fields@.len()
                        implies ty_in(m, s2, #[trigger] a.variants@[k].fields@[i], g, mut2) by { lemma_in_mono2(m, s1, s2, a.variants@[k].fields@[i], f, mut_ok, g, mut2); }
                }
            },
        },
        _ => {},
    }
}

pub proof fn lemma_in_mono(m: MirCrate, s1: spec_fn(Ty) -> bool, s2: spec_fn(Ty) -> bool, t: Ty, fuel: nat, mut_ok: bool)
    requires forall|u: Ty| #[trigger] s1(u) ==> s2(u), ty_in(m, s1, t, fuel, mut_ok),
    ensures ty_in(m, s2, t, fuel, mut_ok),
{
    lemma_in_mono2(m, s1, s2, t, fuel, mut_ok, fuel, mut_ok);
}

/// A set that meets the rule lies in `good_boxes`, so a type good for it is good.
pub proof fn lemma_sub(m: MirCrate, s: spec_fn(Ty) -> bool, t: Ty, fuel: nat, mut_ok: bool)
    requires boxes_ok(m, s), ty_in(m, s, t, fuel, mut_ok),
    ensures ty_sub(m, t, fuel, mut_ok),
{
    lemma_in_mono(m, s, good_boxes(m), t, fuel, mut_ok);
}

/// The contents of a box of the subset are of the subset.
pub proof fn lemma_box_elem(m: MirCrate, t: Ty)
    requires good_boxes(m)(t),
    ensures box_elem(m, t) matches Some(e) && ty_sub(m, e, tfuel(m), false),
{
    let s = choose|s: spec_fn(Ty) -> bool| s(t) && #[trigger] boxes_ok(m, s);
    lemma_sub(m, s, box_elem(m, t)->Some_0, tfuel(m), false);
}

fn known(s: &Vec<Ty>, t: Ty) -> (r: bool)
    ensures r == s@.contains(t),
{
    let mut k: usize = 0;
    while k < s.len()
        invariant k <= s@.len(), forall|i: int| 0 <= i < k ==> s@[i] != t,
        decreases s.len() - k,
    {
        if s[k] == t { return true; }
        k += 1;
    }
    false
}

/// The members of `s`.
pub open spec fn mem(s: Seq<Ty>) -> spec_fn(Ty) -> bool { |t: Ty| s.contains(t) }

/// `b` starts with `a`.
pub open spec fn ext(a: Seq<Ty>, b: Seq<Ty>) -> bool { a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> b[i] == #[trigger] a[i] }

proof fn lemma_ext(a: Seq<Ty>, b: Seq<Ty>)
    requires ext(a, b),
    ensures forall|u: Ty| #[trigger] mem(a)(u) ==> mem(b)(u),
{
    assert forall|t: Ty| #[trigger] mem(a)(t) implies mem(b)(t) by { let i = a.index_of(t); assert(b[i] == a[i]); }
}

/// What the walks have found: the boxes met, and per type the fuel at which it was found good for them (0: not found).
pub struct TyMemo { pub s: Vec<Ty>, pub h: Vec<usize> }

pub fn no_types() -> (w: TyMemo)
    ensures forall|m: MirCrate| #[trigger] memo_ok(m, w),
{
    TyMemo { s: Vec::new(), h: Vec::new() }
}

/// The entries hold.
pub open spec fn found(m: MirCrate, w: TyMemo) -> bool {
    forall|t: int| 0 <= t < w.h@.len() && #[trigger] w.h@[t] > 0 ==> ty_in(m, mem(w.s@), t as usize, w.h@[t] as nat, false)
}

/// Between walks: the entries hold, and every box met is good.
pub open spec fn memo_ok(m: MirCrate, w: TyMemo) -> bool { found(m, w) && done(m, w.s@, w.s@.len() as int) }

/// Type ids past this are not remembered (a dump numbers its types from 0).
const MEMO_CAP: usize = 0x100000;

/// `ts[..n]` good at fuel `f1` for the boxes `a`, so at `f2` for `b`.
proof fn lemma_ins(m: MirCrate, a: Seq<Ty>, b: Seq<Ty>, ts: Seq<Ty>, n: int, f1: nat, f2: nat, mut_ok: bool)
    requires ext(a, b), f1 <= f2, forall|i: int| 0 <= i < n ==> ty_in(m, mem(a), #[trigger] ts[i], f1, mut_ok),
    ensures forall|i: int| 0 <= i < n ==> ty_in(m, mem(b), #[trigger] ts[i], f2, mut_ok),
{
    lemma_ext(a, b);
    assert forall|i: int| 0 <= i < n implies ty_in(m, mem(b), #[trigger] ts[i], f2, mut_ok) by { lemma_in_mono2(m, mem(a), mem(b), ts[i], f1, mut_ok, f2, mut_ok); }
}

/// The same for the first `n` variants of a row.
proof fn lemma_vars(m: MirCrate, a: Seq<Ty>, b: Seq<Ty>, vs: Seq<AdtVariant>, n: int, f1: nat, f2: nat, mut_ok: bool)
    requires ext(a, b), f1 <= f2, 0 <= n <= vs.len(), fields_in(m, a, vs, n, f1, mut_ok),
    ensures fields_in(m, b, vs, n, f2, mut_ok),
{
    lemma_ext(a, b);
    assert forall|k: int, i: int| 0 <= k < n && 0 <= i < vs[k].fields@.len() implies ty_in(m, mem(b), #[trigger] vs[k].fields@[i], f2, mut_ok) by {
        lemma_in_mono2(m, mem(a), mem(b), vs[k].fields@[i], f1, mut_ok, f2, mut_ok);
    }
}

pub open spec fn fields_in(m: MirCrate, s: Seq<Ty>, vs: Seq<AdtVariant>, n: int, fuel: nat, mut_ok: bool) -> bool {
    forall|k: int, i: int| 0 <= k < n && 0 <= i < vs[k].fields@.len() ==> ty_in(m, mem(s), #[trigger] vs[k].fields@[i], fuel, mut_ok)
}

fn max(a: usize, b: usize) -> (r: usize)
    ensures r == if a < b { b } else { a },
{
    if a < b { b } else { a }
}

/// The fuel (at least 1) at which all of `ts` are good, 0 if one is not.
fn x_all_in(m: &MirCrate, ts: &Vec<Ty>, fuel: usize, mut_ok: bool, w: &mut TyMemo) -> (r: usize)
    requires found(*m, *old(w)),
    ensures found(*m, *final(w)), ext(old(w).s@, final(w).s@), r <= max_spec(fuel),
        r > 0 ==> forall|i: int| 0 <= i < ts@.len() ==> ty_in(*m, mem(final(w).s@), #[trigger] ts@[i], r as nat, mut_ok),
    decreases fuel, 2nat,
{
    let mut k: usize = 0;
    let mut h: usize = 1;
    while k < ts.len()
        invariant k <= ts@.len(), found(*m, *w), ext(old(w).s@, w.s@), 1 <= h <= max_spec(fuel),
            forall|i: int| 0 <= i < k ==> ty_in(*m, mem(w.s@), #[trigger] ts@[i], h as nat, mut_ok),
        decreases ts.len() - k,
    {
        let ghost s0 = w.s@;
        let g = x_ty_in(m, ts[k], fuel, mut_ok, w);
        if g == 0 { return 0; }
        let h2 = max(h, g);
        proof {
            lemma_ins(*m, s0, w.s@, ts@, k as int, h as nat, h2 as nat, mut_ok);
            lemma_in_mono2(*m, mem(w.s@), mem(w.s@), ts@[k as int], g as nat, mut_ok, h2 as nat, mut_ok);
        }
        h = h2;
        k += 1;
    }
    h
}

/// At least 1.
pub open spec fn max_spec(fuel: usize) -> usize { if fuel == 0 { 1 } else { fuel } }

/// `ty_in` of the boxes met so far, to which it adds the ones it meets: the fuel `t` needs at most, 0 if it is not good.
pub fn x_ty_in(m: &MirCrate, t: Ty, fuel: usize, mut_ok: bool, w: &mut TyMemo) -> (r: usize)
    requires found(*m, *old(w)),
    ensures found(*m, *final(w)), ext(old(w).s@, final(w).s@), r <= fuel, r > 0 ==> ty_in(*m, mem(final(w).s@), t, r as nat, mut_ok),
    decreases fuel, 1nat,
{
    if t < w.h.len() && w.h[t] > 0 && w.h[t] <= fuel {
        proof { lemma_in_mono2(*m, mem(w.s@), mem(w.s@), t, w.h@[t as int] as nat, false, w.h@[t as int] as nat, mut_ok); }
        return w.h[t];
    }
    let r = x_ty_walk(m, t, fuel, mut_ok, w);
    // a type good with `&mut` allowed is remembered by what is below it
    if r > 0 && !mut_ok && t < MEMO_CAP {
        while w.h.len() <= t
            invariant found(*m, *w), ext(old(w).s@, w.s@), t < MEMO_CAP, ty_in(*m, mem(w.s@), t, r as nat, mut_ok),
            decreases t + 1 - w.h.len(),
        {
            w.h.push(0);
        }
        w.h.set(t, r);
    }
    r
}

fn x_ty_walk(m: &MirCrate, t: Ty, fuel: usize, mut_ok: bool, w: &mut TyMemo) -> (r: usize)
    requires found(*m, *old(w)),
    ensures found(*m, *final(w)), ext(old(w).s@, final(w).s@), r <= fuel, r > 0 ==> ty_in(*m, mem(final(w).s@), t, r as nat, mut_ok),
    decreases fuel, 0nat,
{
    if fuel < 2 { return 0; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return 0 };
    let g = match r {
        RigidTy::Bool | RigidTy::Int(_) | RigidTy::Uint(_) => if x_int_of(r).is_some() { return 1; } else { return 0; },
        RigidTy::Str | RigidTy::Never | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) | RigidTy::Closure(_, _) => return 1,
        RigidTy::Pat(base, _) => x_ty_in(m, *base, f, mut_ok, w),
        RigidTy::Tuple(ts) => x_all_in(m, ts, f, mut_ok, w),
        RigidTy::Array(e, _) => x_ty_in(m, *e, f, mut_ok, w),
        RigidTy::Slice(e) => x_ty_in(m, *e, f, mut_ok, w),
        RigidTy::Ref(_, p, mu) => {
            if !(matches!(mu, Mutability::Not) || mut_ok) || matches!(mu, Mutability::Unknown(_)) { return 0; }
            x_ty_in(m, *p, f, false, w)
        },
        RigidTy::Adt(_, _) => match x_vec_elem(m, t) {
            Some(e) => x_ty_in(m, e, f, false, w),
            None => match x_adt_row(m, t) {
                Some(a) => {
                    if a.is_box {
                        if !known(&w.s, t) {
                            let ghost w0 = *w;
                            w.s.push(t);
                            proof {
                                assert(w.s@[w0.s@.len() as int] == t);
                                lemma_found_ext(*m, w0, *w);
                            }
                        }
                        proof { assert(mem(w.s@)(t)); }
                        return 1;
                    }
                    if matches!(a.kind, AdtKind::Union) || matches!(a.kind, AdtKind::Unknown(_)) || bytes_eq(a.name.as_slice(), b"std::cell::UnsafeCell") { return 0; }
                    x_vars_in(m, &a.variants, f, mut_ok, w)
                },
                None => return 0,
            },
        },
        _ => return 0,
    };
    if g == 0 { 0 } else { g + 1 }
}

/// The fuel at which all fields of `vs` are good, 0 if one is not.
fn x_vars_in(m: &MirCrate, vs: &Vec<AdtVariant>, f: usize, mut_ok: bool, w: &mut TyMemo) -> (r: usize)
    requires found(*m, *old(w)), f > 0,
    ensures found(*m, *final(w)), ext(old(w).s@, final(w).s@), r <= f, r > 0 ==> fields_in(*m, final(w).s@, vs@, vs@.len() as int, r as nat, mut_ok),
    decreases f, 3nat,
{
    let mut k: usize = 0;
    let mut h: usize = 1;
    while k < vs.len()
        invariant k <= vs@.len(), found(*m, *w), ext(old(w).s@, w.s@), 1 <= h <= f, fields_in(*m, w.s@, vs@, k as int, h as nat, mut_ok),
        decreases vs.len() - k,
    {
        let ghost s0 = w.s@;
        let g = x_all_in(m, &vs[k].fields, f, mut_ok, w);
        if g == 0 { return 0; }
        let h2 = max(h, g);
        proof {
            lemma_vars(*m, s0, w.s@, vs@, k as int, h as nat, h2 as nat, mut_ok);
            lemma_ext(w.s@, w.s@);
            lemma_ins(*m, w.s@, w.s@, vs@[k as int].fields@, vs@[k as int].fields@.len() as int, g as nat, h2 as nat, mut_ok);
        }
        h = h2;
        k += 1;
    }
    h
}

proof fn lemma_found_ext(m: MirCrate, a: TyMemo, b: TyMemo)
    requires found(m, a), ext(a.s@, b.s@), a.h == b.h,
    ensures found(m, b),
{
    lemma_ext(a.s@, b.s@);
    assert forall|t: int| 0 <= t < b.h@.len() && #[trigger] b.h@[t] > 0 implies ty_in(m, mem(b.s@), t as usize, b.h@[t] as nat, false) by {
        lemma_in_mono(m, mem(a.s@), mem(b.s@), t as usize, a.h@[t] as nat, false);
    }
}

/// The first `n` boxes of `s` have contents good for `s`.
pub open spec fn done(m: MirCrate, s: Seq<Ty>, n: int) -> bool {
    n <= s.len() && forall|i: int| 0 <= i < n ==> (box_elem(m, #[trigger] s[i]) matches Some(e) && ty_in(m, mem(s), e, tfuel(m), false))
}

proof fn lemma_done(m: MirCrate, a: Seq<Ty>, b: Seq<Ty>, n: int)
    requires ext(a, b), done(m, a, n), 0 <= n,
    ensures done(m, b, n),
{
    lemma_ext(a, b);
    assert forall|i: int| 0 <= i < n implies (box_elem(m, #[trigger] b[i]) matches Some(e) && ty_in(m, mem(b), e, tfuel(m), false)) by {
        assert(b[i] == a[i]);
        lemma_in_mono(m, mem(a), mem(b), box_elem(m, a[i])->Some_0, tfuel(m), false);
    }
}

/// `ty_sub` at the subset's fuel, with what earlier walks found.
pub fn x_ty_sub(m: &MirCrate, t: Ty, tf: usize, mut_ok: bool, w: &mut TyMemo) -> (r: bool)
    requires tf as nat == tfuel(*m), memo_ok(*m, *old(w)),
    ensures r ==> ty_sub(*m, t, tf as nat, mut_ok), memo_ok(*m, *final(w)),
{
    let r = x_ty_sub1(m, t, tf, mut_ok, w);
    // the boxes met on the way to a refusal may be bad
    if !r { *w = no_types(); }
    r
}

fn x_ty_sub1(m: &MirCrate, t: Ty, tf: usize, mut_ok: bool, w: &mut TyMemo) -> (r: bool)
    requires tf as nat == tfuel(*m), memo_ok(*m, *old(w)),
    ensures r ==> ty_sub(*m, t, tf as nat, mut_ok) && memo_ok(*m, *final(w)),
{
    let mut k = w.s.len();
    let ghost o = w.s@;
    let g = x_ty_in(m, t, tf, mut_ok, w);
    if g == 0 { return false; }
    proof {
        lemma_done(*m, o, w.s@, k as int);
        lemma_in_mono2(*m, mem(w.s@), mem(w.s@), t, g as nat, mut_ok, tf as nat, mut_ok);
    }
    // each round takes one box more; there are finitely many types, but it is the fuel that says so to Verus
    let mut left: usize = usize::MAX;
    while k < w.s.len()
        invariant k <= w.s@.len(), tf as nat == tfuel(*m), found(*m, *w), done(*m, w.s@, k as int), ty_in(*m, mem(w.s@), t, tf as nat, mut_ok),
        decreases left,
    {
        if left == 0 { return false; }
        left -= 1;
        let e = match x_box_elem(m, w.s[k]) { Some(e) => e, None => return false };
        let ghost s0 = w.s@;
        let g = x_ty_in(m, e, tf, false, w);
        if g == 0 { return false; }
        proof {
            lemma_done(*m, s0, w.s@, k as int);
            lemma_ext(s0, w.s@);
            lemma_in_mono(*m, mem(s0), mem(w.s@), t, tf as nat, mut_ok);
            lemma_in_mono2(*m, mem(w.s@), mem(w.s@), e, g as nat, false, tf as nat, false);
            assert(w.s@[k as int] == s0[k as int]);
        }
        k += 1;
    }
    proof {
        let s = w.s@;
        assert(boxes_ok(*m, mem(s))) by {
            assert forall|u: Ty| #[trigger] mem(s)(u) implies (box_elem(*m, u) matches Some(e) && ty_in(*m, mem(s), e, tfuel(*m), false)) by {
                let i = s.index_of(u);
                assert(s[i] == u);
            }
        }
        lemma_sub(*m, mem(s), t, tf as nat, mut_ok);
    }
    true
}

pub fn x_sig_ok(m: &MirCrate, b: &Body, w: &mut TyMemo) -> (r: bool)
    requires memo_ok(*m, *old(w)),
    ensures r ==> sig_ok(*m, *b), memo_ok(*m, *final(w)),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return false };
    if !(b.arg_count < b.locals.len() && x_ty_sub(m, b.locals[0].ty, tf, false, w)) { return false; }
    let mut k: usize = 1;
    while k <= b.arg_count && k < b.locals.len()
        invariant
            1 <= k <= b.arg_count + 1, b.arg_count < b.locals@.len(), tf as nat == tfuel(*m), memo_ok(*m, *w),
            forall|i: int| 1 <= i < k ==> match rigid(*m, #[trigger] b.locals@[i].ty) {
                Some(RigidTy::Ref(_, p, Mutability::Mut)) => ty_sub(*m, p, tfuel(*m), false),
                _ => ty_sub(*m, b.locals@[i].ty, tfuel(*m), false),
            },
        decreases b.arg_count + 1 - k,
    {
        let t = b.locals[k].ty;
        let ok = match x_rigid(m, t) {
            Some(RigidTy::Ref(_, p, Mutability::Mut)) => x_ty_sub(m, *p, tf, false, w),
            _ => x_ty_sub(m, t, tf, false, w),
        };
        if !ok { return false; }
        k += 1;
    }
    true
}

pub fn x_locals_ok(m: &MirCrate, b: &Body, w: &mut TyMemo) -> (r: bool)
    requires memo_ok(*m, *old(w)),
    ensures r && names_ok(*m, *b) ==> locals_ok(*m, *b), memo_ok(*m, *final(w)),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return false };
    let mut k: usize = 0;
    while k < b.locals.len()
        invariant k <= b.locals@.len(), tf as nat == tfuel(*m), memo_ok(*m, *w),
            forall|i: int| 0 <= i < k ==> ty_sub(*m, #[trigger] b.locals@[i].ty, tfuel(*m), true),
        decreases b.locals.len() - k,
    {
        if !x_ty_sub(m, b.locals[k].ty, tf, true, w) { return false; }
        k += 1;
    }
    true
}

} // verus!
