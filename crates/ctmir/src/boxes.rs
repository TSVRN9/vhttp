//! `ty_sub`, the subset's types: `good_boxes` meets its own rule (it is the greatest set that does), and the exec walk,
//! which collects the boxes it meets and then checks each one's contents.
use crate::json::bytes_eq;
use crate::look::{x_adt_row, x_box_elem, x_int_of, x_rigid, x_tfuel, x_vec_elem};
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem::*;
use vstd::prelude::*;

verus! {

pub proof fn lemma_in_mono(m: MirCrate, s1: spec_fn(Ty) -> bool, s2: spec_fn(Ty) -> bool, t: Ty, fuel: nat, mut_ok: bool)
    requires forall|u: Ty| #[trigger] s1(u) ==> s2(u), ty_in(m, s1, t, fuel, mut_ok),
    ensures ty_in(m, s2, t, fuel, mut_ok),
    decreases fuel,
{
    let f = (fuel - 1) as nat;
    match rigid(m, t)->Some_0 {
        RigidTy::Pat(base, _) => lemma_in_mono(m, s1, s2, base, f, mut_ok),
        RigidTy::Tuple(ts) => {
            assert forall|k: int| 0 <= k < ts@.len() implies ty_in(m, s2, #[trigger] ts@[k], f, mut_ok) by { lemma_in_mono(m, s1, s2, ts@[k], f, mut_ok); }
        },
        RigidTy::Array(e, _) => lemma_in_mono(m, s1, s2, e, f, mut_ok),
        RigidTy::Slice(e) => lemma_in_mono(m, s1, s2, e, f, mut_ok),
        RigidTy::Ref(_, p, _) => lemma_in_mono(m, s1, s2, p, f, false),
        RigidTy::Adt(_, _) => match vec_elem(m, t) {
            Some(e) => lemma_in_mono(m, s1, s2, e, f, false),
            None => {
                let a = adt_row(m, t)->Some_0;
                if !a.is_box {
                    assert forall|k: int, i: int| 0 <= k < a.variants@.len() && 0 <= i < a.variants@[k].fields@.len()
                        implies ty_in(m, s2, #[trigger] a.variants@[k].fields@[i], f, mut_ok) by { lemma_in_mono(m, s1, s2, a.variants@[k].fields@[i], f, mut_ok); }
                }
            },
        },
        _ => {},
    }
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

proof fn lemma_ins(m: MirCrate, a: Seq<Ty>, b: Seq<Ty>, ts: Seq<Ty>, n: int, fuel: nat, mut_ok: bool)
    requires ext(a, b), forall|i: int| 0 <= i < n ==> ty_in(m, mem(a), #[trigger] ts[i], fuel, mut_ok),
    ensures forall|i: int| 0 <= i < n ==> ty_in(m, mem(b), #[trigger] ts[i], fuel, mut_ok),
{
    lemma_ext(a, b);
    assert forall|i: int| 0 <= i < n implies ty_in(m, mem(b), #[trigger] ts[i], fuel, mut_ok) by { lemma_in_mono(m, mem(a), mem(b), ts[i], fuel, mut_ok); }
}

fn x_all_in(m: &MirCrate, ts: &Vec<Ty>, fuel: usize, mut_ok: bool, s: &mut Vec<Ty>) -> (r: bool)
    ensures ext(old(s)@, final(s)@), r ==> forall|i: int| 0 <= i < ts@.len() ==> ty_in(*m, mem(final(s)@), #[trigger] ts@[i], fuel as nat, mut_ok),
    decreases fuel, 1nat,
{
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), ext(old(s)@, s@), forall|i: int| 0 <= i < k ==> ty_in(*m, mem(s@), #[trigger] ts@[i], fuel as nat, mut_ok),
        decreases ts.len() - k,
    {
        let ghost s0 = s@;
        if !x_ty_in(m, ts[k], fuel, mut_ok, s) { return false; }
        proof { lemma_ins(*m, s0, s@, ts@, k as int, fuel as nat, mut_ok); }
        k += 1;
    }
    true
}

/// `ty_in` of the boxes met so far, `s`, to which it adds the ones it meets.
pub fn x_ty_in(m: &MirCrate, t: Ty, fuel: usize, mut_ok: bool, s: &mut Vec<Ty>) -> (r: bool)
    ensures ext(old(s)@, final(s)@), r ==> ty_in(*m, mem(final(s)@), t, fuel as nat, mut_ok),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return false };
    match r {
        RigidTy::Bool | RigidTy::Int(_) | RigidTy::Uint(_) => x_int_of(r).is_some(),
        RigidTy::Str | RigidTy::Never | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) | RigidTy::Closure(_, _) => true,
        RigidTy::Pat(base, _) => x_ty_in(m, *base, f, mut_ok, s),
        RigidTy::Tuple(ts) => x_all_in(m, ts, f, mut_ok, s),
        RigidTy::Array(e, _) => x_ty_in(m, *e, f, mut_ok, s),
        RigidTy::Slice(e) => x_ty_in(m, *e, f, mut_ok, s),
        RigidTy::Ref(_, p, mu) => (matches!(mu, Mutability::Not) || mut_ok) && !matches!(mu, Mutability::Unknown(_)) && x_ty_in(m, *p, f, false, s),
        RigidTy::Adt(_, _) => match x_vec_elem(m, t) {
            Some(e) => x_ty_in(m, e, f, false, s),
            None => match x_adt_row(m, t) {
                Some(a) => if a.is_box {
                    if !known(s, t) {
                        let ghost s0 = s@;
                        s.push(t);
                        proof { assert(s@[s0.len() as int] == t); }
                    }
                    proof { assert(mem(s@)(t)); }
                    true
                } else {
                    if matches!(a.kind, AdtKind::Union) || matches!(a.kind, AdtKind::Unknown(_)) || bytes_eq(a.name.as_slice(), b"std::cell::UnsafeCell") { return false; }
                    let mut k: usize = 0;
                    while k < a.variants.len()
                        invariant k <= a.variants@.len(), ext(old(s)@, s@), f < fuel,
                            forall|kk: int, i: int| 0 <= kk < k && 0 <= i < a.variants@[kk].fields@.len()
                                ==> ty_in(*m, mem(s@), #[trigger] a.variants@[kk].fields@[i], f as nat, mut_ok),
                        decreases a.variants.len() - k,
                    {
                        let ghost s0 = s@;
                        if !x_all_in(m, &a.variants[k].fields, f, mut_ok, s) { return false; }
                        proof {
                            assert forall|kk: int, i: int| 0 <= kk < k + 1 && 0 <= i < a.variants@[kk].fields@.len()
                                implies ty_in(*m, mem(s@), #[trigger] a.variants@[kk].fields@[i], f as nat, mut_ok) by {
                                if kk < k { lemma_ext(s0, s@); lemma_in_mono(*m, mem(s0), mem(s@), a.variants@[kk].fields@[i], f as nat, mut_ok); }
                            }
                        }
                        k += 1;
                    }
                    true
                },
                None => false,
            },
        },
        _ => false,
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

/// `ty_sub` at the subset's fuel. `s` holds the boxes checked so far, so a second type costs only its own walk.
pub fn x_ty_sub(m: &MirCrate, t: Ty, tf: usize, mut_ok: bool, s: &mut Vec<Ty>) -> (r: bool)
    requires tf as nat == tfuel(*m), done(*m, old(s)@, old(s)@.len() as int),
    ensures r ==> ty_sub(*m, t, tf as nat, mut_ok) && done(*m, final(s)@, final(s)@.len() as int), ext(old(s)@, final(s)@),
{
    let mut k = s.len();
    let ghost o = s@;
    if !x_ty_in(m, t, tf, mut_ok, s) { return false; }
    proof { lemma_done(*m, o, s@, k as int); }
    // each round takes one box more; there are finitely many types, but it is the fuel that says so to Verus
    let mut left: usize = usize::MAX;
    while k < s.len()
        invariant k <= s@.len(), tf as nat == tfuel(*m), ext(o, s@), o == old(s)@, done(*m, s@, k as int), ty_in(*m, mem(s@), t, tf as nat, mut_ok),
        decreases left,
    {
        if left == 0 { return false; }
        left -= 1;
        let e = match x_box_elem(m, s[k]) { Some(e) => e, None => return false };
        let ghost s0 = s@;
        if !x_ty_in(m, e, tf, false, s) { return false; }
        proof {
            lemma_done(*m, s0, s@, k as int);
            lemma_ext(s0, s@);
            lemma_in_mono(*m, mem(s0), mem(s@), t, tf as nat, mut_ok);
            assert(s@[k as int] == s0[k as int]);
        }
        k += 1;
    }
    proof {
        assert(boxes_ok(*m, mem(s@))) by {
            assert forall|u: Ty| #[trigger] mem(s@)(u) implies (box_elem(*m, u) matches Some(e) && ty_in(*m, mem(s@), e, tfuel(*m), false)) by {
                let i = s@.index_of(u);
                assert(s@[i] == u);
            }
        }
        lemma_sub(*m, mem(s@), t, tf as nat, mut_ok);
    }
    true
}

pub fn x_sig_ok(m: &MirCrate, b: &Body) -> (r: bool)
    ensures r ==> sig_ok(*m, *b),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return false };
    let mut s: Vec<Ty> = Vec::new();
    if !(b.arg_count < b.locals.len() && x_ty_sub(m, b.locals[0].ty, tf, false, &mut s)) { return false; }
    let mut k: usize = 1;
    while k <= b.arg_count && k < b.locals.len()
        invariant
            1 <= k <= b.arg_count + 1, b.arg_count < b.locals@.len(), tf as nat == tfuel(*m), done(*m, s@, s@.len() as int),
            forall|i: int| 1 <= i < k ==> match rigid(*m, #[trigger] b.locals@[i].ty) {
                Some(RigidTy::Ref(_, p, Mutability::Mut)) => ty_sub(*m, p, tfuel(*m), false),
                _ => ty_sub(*m, b.locals@[i].ty, tfuel(*m), false),
            },
        decreases b.arg_count + 1 - k,
    {
        let t = b.locals[k].ty;
        let ok = match x_rigid(m, t) {
            Some(RigidTy::Ref(_, p, Mutability::Mut)) => x_ty_sub(m, *p, tf, false, &mut s),
            _ => x_ty_sub(m, t, tf, false, &mut s),
        };
        if !ok { return false; }
        k += 1;
    }
    true
}

pub fn x_locals_ok(m: &MirCrate, b: &Body) -> (r: bool)
    ensures r && names_ok(*m, *b) ==> locals_ok(*m, *b),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return false };
    let mut s: Vec<Ty> = Vec::new();
    // the locals' types found good: a body names few types many times
    let mut good: Vec<Ty> = Vec::new();
    let mut k: usize = 0;
    while k < b.locals.len()
        invariant k <= b.locals@.len(), tf as nat == tfuel(*m), done(*m, s@, s@.len() as int),
            forall|i: int| 0 <= i < good@.len() ==> ty_sub(*m, #[trigger] good@[i], tfuel(*m), true),
            forall|i: int| 0 <= i < k ==> ty_sub(*m, #[trigger] b.locals@[i].ty, tfuel(*m), true),
        decreases b.locals.len() - k,
    {
        let t = b.locals[k].ty;
        if !known(&good, t) {
            if !x_ty_sub(m, t, tf, true, &mut s) { return false; }
            good.push(t);
        } else {
            proof { assert(good@[good@.index_of(t)] == t); }
        }
        k += 1;
    }
    true
}

} // verus!
