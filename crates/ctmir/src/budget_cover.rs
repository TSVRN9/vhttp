//! Coverage of the relative-cost run (carryover sc-budget-unticked): every body of the dump that takes `byteq`'s
//! Budget, an item's or a generic fn's instance, is a `cost-root` of the policy, so a budgeted fn cannot be left out of
//! the run: `pipeline` refuses the dump and names it. A type carries the Budget if any type it is made of does (references, tuples, generic arguments, fields), or if the
//! dump does not say what it is made of. The run then says of each root whether its ticks pay its steps (`cost_rel_mir`) or why not.
#[allow(unused_imports)]
use crate::json::bytes_eq;
use crate::mir::*;
use crate::policy::Policy;
use vstd::prelude::*;

verus! {

pub open spec fn budget_name() -> Seq<u8> { b"byteq::budget::Budget"@ }

/// `t` is the Budget.
pub open spec fn is_budget(m: MirCrate, t: Ty) -> bool {
    exists|k: int| 0 <= k < m.adts@.len() && (#[trigger] m.adts@[k]).ty == t && m.adts@[k].name@ == budget_name()
}

/// A generic argument names `u`.
pub open spec fn args_hold(gs: Seq<GenericArgKind>, u: Ty) -> bool {
    exists|g: int| 0 <= g < gs.len() && #[trigger] gs[g] == GenericArgKind::Type(u)
}

/// A type of kind `k` is made of `u` (an ADT's fields are in its own table: `holds`).
pub open spec fn kind_holds(k: TyKind, u: Ty) -> bool {
    match k {
        TyKind::RigidTy(RigidTy::Ref(_, v, _)) => v == u,
        TyKind::RigidTy(RigidTy::RawPtr(v, _)) => v == u,
        TyKind::RigidTy(RigidTy::Array(v, _)) => v == u,
        TyKind::RigidTy(RigidTy::Pat(v, _)) => v == u,
        TyKind::RigidTy(RigidTy::Slice(v)) => v == u,
        TyKind::RigidTy(RigidTy::Tuple(vs)) => vs@.contains(u),
        TyKind::RigidTy(RigidTy::Adt(_, gs)) => args_hold(gs.0@, u),
        TyKind::RigidTy(RigidTy::FnDef(_, gs)) => args_hold(gs.0@, u),
        TyKind::RigidTy(RigidTy::Closure(_, gs)) => args_hold(gs.0@, u),
        _ => false,
    }
}

/// `kind_holds` lists all a type of kind `k` is made of. False for `dyn`, a coroutine, an alias, a parameter and whatever
/// the dump does not name. A fn pointer is a code address: it holds no value, whatever its signature takes (a closure's
/// arguments name its signature as one).
pub open spec fn kind_known(k: TyKind) -> bool {
    match k {
        TyKind::RigidTy(r) => match r {
            RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str | RigidTy::Never | RigidTy::FnPtr(_) => true,
            RigidTy::Ref(..) | RigidTy::RawPtr(..) | RigidTy::Array(..) | RigidTy::Pat(..) | RigidTy::Slice(_) | RigidTy::Tuple(_) => true,
            RigidTy::Adt(_, gs) => args_known(gs.0@),
            RigidTy::FnDef(_, gs) => args_known(gs.0@),
            RigidTy::Closure(_, gs) => args_known(gs.0@),
            _ => false,
        },
        _ => false,
    }
}

pub open spec fn args_known(gs: Seq<GenericArgKind>) -> bool {
    forall|g: int| 0 <= g < gs.len() ==> !(#[trigger] gs[g] is Unknown)
}

pub open spec fn field_of(a: Adt, u: Ty) -> bool {
    exists|v: int| 0 <= v < a.variants@.len() && (#[trigger] a.variants@[v]).fields@.contains(u)
}

/// `t` is directly made of `u`: referent, element, component, generic argument, or a field of a variant.
pub open spec fn holds(m: MirCrate, t: Ty, u: Ty) -> bool {
    ||| exists|k: int| 0 <= k < m.tys@.len() && (#[trigger] m.tys@[k]).id == t && kind_holds(m.tys@[k].kind, u)
    ||| exists|k: int| 0 <= k < m.adts@.len() && (#[trigger] m.adts@[k]).ty == t && field_of(m.adts@[k], u)
}

/// The dump says what `t` is made of: it has a row, each of its rows is of a known kind, and an ADT has its fields' row.
pub open spec fn known(m: MirCrate, t: Ty) -> bool {
    &&& exists|k: int| 0 <= k < m.tys@.len() && (#[trigger] m.tys@[k]).id == t
    &&& forall|k: int| 0 <= k < m.tys@.len() && (#[trigger] m.tys@[k]).id == t ==> kind_known(m.tys@[k].kind)
        && (m.tys@[k].kind is RigidTy && m.tys@[k].kind->RigidTy_0 is Adt ==> has_adt(m, t))
}

pub open spec fn has_adt(m: MirCrate, t: Ty) -> bool {
    exists|k: int| 0 <= k < m.adts@.len() && (#[trigger] m.adts@[k]).ty == t
}

/// At most `n` steps of `holds` lead from `t` to the Budget, or to a type the dump does not describe.
pub open spec fn carries_n(m: MirCrate, t: Ty, n: nat) -> bool
    decreases n,
{
    is_budget(m, t) || !known(m, t) || n > 0 && exists|u: Ty| #[trigger] holds(m, t, u) && carries_n(m, u, (n - 1) as nat)
}

/// `t` carries the Budget: a type reachable from it is the Budget, or may be (fail closed: it is not in the dump's table).
pub open spec fn budget_ty(m: MirCrate, t: Ty) -> bool {
    exists|n: nat| carries_n(m, t, n)
}

/// No type of `c` is the Budget or unknown, and what a type of `c` is made of is in `c` or `d`.
pub open spec fn clean(m: MirCrate, c: Seq<Ty>, d: Seq<Ty>) -> bool {
    forall|i: int| 0 <= i < c.len() ==> clean_at(m, #[trigger] c[i], d)
}

pub open spec fn clean_at(m: MirCrate, t: Ty, d: Seq<Ty>) -> bool {
    !is_budget(m, t) && known(m, t) && forall|u: Ty| #[trigger] holds(m, t, u) ==> d.contains(u)
}

proof fn lemma_clean(m: MirCrate, c: Seq<Ty>, t: Ty, n: nat)
    requires clean(m, c, c), c.contains(t),
    ensures !carries_n(m, t, n),
    decreases n,
{
    let i = choose|i: int| 0 <= i < c.len() && c[i] == t;
    assert(clean_at(m, c[i], c));
    if n > 0 {
        assert forall|u: Ty| #[trigger] holds(m, t, u) implies !carries_n(m, u, (n - 1) as nat) by {
            lemma_clean(m, c, u, (n - 1) as nat);
        }
    }
}

/// A parameter of `b` carries the Budget (locals `1..=arg_count` are the parameters).
pub open spec fn budgeted(m: MirCrate, b: Body) -> bool {
    b.arg_count >= b.locals@.len()
        || exists|a: int| 1 <= a <= b.arg_count && a < b.locals@.len() && budget_ty(m, (#[trigger] b.locals@[a]).ty)
}

/// Instance `i` is the instance of a ghost item, which the shipped build erases to a stub.
pub open spec fn inst_ghost(m: MirCrate, i: int) -> bool {
    exists|k: int| 0 <= k < m.items@.len() && #[trigger] crate::rel::item_ghost(m, k) && m.items@[k].inst == Some(m.insts@[i].id)
}

/// A library crate, whose fns name no Budget: one instantiated at a type that holds it can lower none, and its steps are
/// counted at its caller.
pub open spec fn lib_crate(s: Seq<u8>) -> bool {
    s == b"core"@ || s == b"alloc"@ || s == b"std"@ || s == b"vstd"@ || s == b"verus_builtin"@
}

/// Instance `i`, no ghost fn and no library fn, has a body that takes the Budget.
pub open spec fn budget_inst(m: MirCrate, i: int) -> bool {
    !lib_crate(m.insts@[i].krate@) && !inst_ghost(m, i) && (m.insts@[i].body matches Some(b) && budgeted(m, b))
}

/// **Coverage**: every body of the dump that takes the Budget is a cost root, an item's or a generic fn's instance. (A
/// generic item has no body of its own; the binary's dump holds the instances the server runs.)
pub open spec fn budget_covered(m: MirCrate, pol: Policy) -> bool {
    forall|i: int| 0 <= i < m.insts@.len() && #[trigger] budget_inst(m, i) ==> crate::rel::views(pol.cost_roots@).contains(root_name(m, i))
}

/// Instance `i` is an item's own.
pub open spec fn of_item(m: MirCrate, i: int) -> bool {
    exists|k: int| 0 <= k < m.items@.len() && (#[trigger] m.items@[k]).inst == Some(m.insts@[i].id)
}

/// The name instance `i` has as a root (`root_of`): its key if it is an item's, else its full name.
pub open spec fn root_name(m: MirCrate, i: int) -> Seq<u8> { if of_item(m, i) { m.insts@[i].key@ } else { m.insts@[i].name@ } }

pub fn is_budget_x(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r == is_budget(*m, t),
{
    let mut k: usize = 0;
    while k < m.adts.len()
        invariant k <= m.adts@.len(), forall|q: int| 0 <= q < k ==> !((#[trigger] m.adts@[q]).ty == t && m.adts@[q].name@ == budget_name()),
        decreases m.adts.len() - k,
    {
        if m.adts[k].ty == t && bytes_eq(m.adts[k].name.as_slice(), b"byteq::budget::Budget") { return true; }
        k += 1;
    }
    false
}

pub fn has_ty(v: &Vec<Ty>, t: Ty) -> (r: bool)
    ensures r == v@.contains(t),
{
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), forall|q: int| 0 <= q < k ==> v@[q] != t,
        decreases v.len() - k,
    {
        if v[k] == t { return true; }
        k += 1;
    }
    false
}

/// `s` grew at its end only.
spec fn grown(o: Seq<Ty>, s: Seq<Ty>) -> bool { o.len() <= s.len() && s.subrange(0, o.len() as int) == o }

proof fn lemma_grown(d: Seq<Ty>, o: Seq<Ty>, s: Seq<Ty>, u: Ty)
    requires grown(o, s), (d + o).contains(u),
    ensures (d + s).contains(u),
{
    let i = choose|i: int| 0 <= i < (d + o).len() && (d + o)[i] == u;
    if i >= d.len() { assert(s.subrange(0, o.len() as int)[i - d.len()] == s[i - d.len()]); }
    assert((d + s)[i] == u);
}

/// Adds `u` to `s` unless `d` or `s` has it.
fn add(d: &Vec<Ty>, s: &mut Vec<Ty>, u: Ty)
    ensures grown(old(s)@, final(s)@), (d@ + final(s)@).contains(u),
{
    let ghost o = s@;
    if has_ty(d, u) {
        proof { let i = choose|i: int| 0 <= i < d@.len() && d@[i] == u; assert((d@ + s@)[i] == u); assert(grown(o, s@)) by { assert(s@.subrange(0, o.len() as int) =~= o); } }
        return;
    }
    if has_ty(s, u) {
        proof { let i = choose|i: int| 0 <= i < s@.len() && s@[i] == u; assert((d@ + s@)[d@.len() + i] == u); assert(s@.subrange(0, o.len() as int) =~= o); }
        return;
    }
    s.push(u);
    proof { assert((d@ + s@)[(d@.len() + o.len()) as int] == u); assert(s@.subrange(0, o.len() as int) =~= o); }
}

fn add_all(d: &Vec<Ty>, s: &mut Vec<Ty>, us: &Vec<Ty>)
    ensures grown(old(s)@, final(s)@), forall|u: Ty| #[trigger] us@.contains(u) ==> (d@ + final(s)@).contains(u),
{
    let ghost o = s@;
    let mut k: usize = 0;
    proof { assert(s@.subrange(0, o.len() as int) =~= o); }
    while k < us.len()
        invariant k <= us@.len(), grown(o, s@), forall|q: int| 0 <= q < k ==> (d@ + s@).contains(#[trigger] us@[q]),
        decreases us.len() - k,
    {
        let ghost s0 = s@;
        add(d, s, us[k]);
        proof {
            assert forall|q: int| 0 <= q < k + 1 implies (d@ + s@).contains(#[trigger] us@[q]) by { if q < k { lemma_grown(d@, s0, s@, us@[q]); } }
            assert(s@.subrange(0, o.len() as int) =~= s@.subrange(0, s0.len() as int).subrange(0, o.len() as int));
        }
        k += 1;
    }
}

/// Adds the types `gs` names; false if one is unknown.
fn add_args(d: &Vec<Ty>, s: &mut Vec<Ty>, gs: &Vec<GenericArgKind>) -> (r: bool)
    ensures r ==> grown(old(s)@, final(s)@) && args_known(gs@) && forall|u: Ty| #[trigger] args_hold(gs@, u) ==> (d@ + final(s)@).contains(u),
{
    let ghost o = s@;
    let mut k: usize = 0;
    proof { assert(s@.subrange(0, o.len() as int) =~= o); }
    while k < gs.len()
        invariant
            k <= gs@.len(), grown(o, s@),
            forall|q: int| 0 <= q < k ==> !(#[trigger] gs@[q] is Unknown),
            forall|q: int| 0 <= q < k ==> (#[trigger] gs@[q] matches GenericArgKind::Type(u) ==> (d@ + s@).contains(u)),
        decreases gs.len() - k,
    {
        let ghost s0 = s@;
        match &gs[k] {
            GenericArgKind::Unknown(_) => { return false; },
            GenericArgKind::Type(u) => { add(d, s, *u); },
            _ => { proof { assert(s@.subrange(0, s0.len() as int) =~= s0); } },
        }
        proof {
            assert forall|q: int| 0 <= q < k + 1 implies (#[trigger] gs@[q] matches GenericArgKind::Type(u) ==> (d@ + s@).contains(u)) by {
                if q < k { if let GenericArgKind::Type(u) = gs@[q] { lemma_grown(d@, s0, s@, u); } }
            }
            assert(s@.subrange(0, o.len() as int) =~= s@.subrange(0, s0.len() as int).subrange(0, o.len() as int));
        }
        k += 1;
    }
    true
}

/// Adds what a type of kind `k` is made of; false if the kind does not say.
fn add_kind(d: &Vec<Ty>, s: &mut Vec<Ty>, k: &TyKind) -> (r: bool)
    ensures r ==> grown(old(s)@, final(s)@) && kind_known(*k) && forall|u: Ty| #[trigger] kind_holds(*k, u) ==> (d@ + final(s)@).contains(u),
{
    proof { assert(s@.subrange(0, s@.len() as int) =~= s@); }
    let r = match k { TyKind::RigidTy(r) => r, _ => { return false; } };
    match r {
        RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str | RigidTy::Never | RigidTy::FnPtr(_) => true,
        RigidTy::Ref(_, v, _) => { add(d, s, *v); true },
        RigidTy::RawPtr(v, _) => { add(d, s, *v); true },
        RigidTy::Array(v, _) => { add(d, s, *v); true },
        RigidTy::Pat(v, _) => { add(d, s, *v); true },
        RigidTy::Slice(v) => { add(d, s, *v); true },
        RigidTy::Tuple(vs) => { add_all(d, s, vs); true },
        RigidTy::Adt(_, gs) => add_args(d, s, &gs.0),
        RigidTy::FnDef(_, gs) => add_args(d, s, &gs.0),
        RigidTy::Closure(_, gs) => add_args(d, s, &gs.0),
        _ => false,
    }
}

/// Adds the field types of `t`'s rows in the ADT table; true if it has one.
fn add_fields(m: &MirCrate, d: &Vec<Ty>, s: &mut Vec<Ty>, t: Ty) -> (r: bool)
    ensures
        grown(old(s)@, final(s)@),
        r == has_adt(*m, t),
        forall|k: int, u: Ty| 0 <= k < m.adts@.len() && (#[trigger] m.adts@[k]).ty == t && #[trigger] field_of(m.adts@[k], u)
            ==> (d@ + final(s)@).contains(u),
{
    let ghost o = s@;
    let mut any = false;
    let mut k: usize = 0;
    proof { assert(s@.subrange(0, o.len() as int) =~= o); }
    while k < m.adts.len()
        invariant
            k <= m.adts@.len(), grown(o, s@),
            any == (exists|q: int| 0 <= q < k && (#[trigger] m.adts@[q]).ty == t),
            forall|q: int, u: Ty| 0 <= q < k && (#[trigger] m.adts@[q]).ty == t && #[trigger] field_of(m.adts@[q], u) ==> (d@ + s@).contains(u),
        decreases m.adts.len() - k,
    {
        if m.adts[k].ty == t {
            any = true;
            let ghost s0 = s@;
            add_variants(d, s, &m.adts[k]);
            proof {
                assert forall|q: int, u: Ty| 0 <= q < k + 1 && (#[trigger] m.adts@[q]).ty == t && #[trigger] field_of(m.adts@[q], u)
                    implies (d@ + s@).contains(u) by { if q < k { lemma_grown(d@, s0, s@, u); } }
                assert(s@.subrange(0, o.len() as int) =~= s@.subrange(0, s0.len() as int).subrange(0, o.len() as int));
            }
        }
        k += 1;
    }
    any
}

fn add_variants(d: &Vec<Ty>, s: &mut Vec<Ty>, a: &Adt)
    ensures grown(old(s)@, final(s)@), forall|u: Ty| #[trigger] field_of(*a, u) ==> (d@ + final(s)@).contains(u),
{
    let ghost o = s@;
    let mut v: usize = 0;
    proof { assert(s@.subrange(0, o.len() as int) =~= o); }
    while v < a.variants.len()
        invariant
            v <= a.variants@.len(), grown(o, s@),
            forall|q: int, u: Ty| 0 <= q < v && #[trigger] a.variants@[q].fields@.contains(u) ==> (d@ + s@).contains(u),
        decreases a.variants.len() - v,
    {
        let ghost s0 = s@;
        add_all(d, s, &a.variants[v].fields);
        proof {
            assert forall|q: int, u: Ty| 0 <= q < v + 1 && #[trigger] a.variants@[q].fields@.contains(u) implies (d@ + s@).contains(u) by {
                if q < v { lemma_grown(d@, s0, s@, u); }
            }
            assert(s@.subrange(0, o.len() as int) =~= s@.subrange(0, s0.len() as int).subrange(0, o.len() as int));
        }
        v += 1;
    }
}

/// Adds what `t` is made of; false if `t` is the Budget or the dump does not describe it.
fn add_parts(m: &MirCrate, d: &Vec<Ty>, s: &mut Vec<Ty>, t: Ty) -> (r: bool)
    ensures r ==> grown(old(s)@, final(s)@) && clean_at(*m, t, d@ + final(s)@),
{
    let ghost o = s@;
    if is_budget_x(m, t) { return false; }
    let adt = add_fields(m, d, s, t);
    let ghost s1 = s@;
    let mut row = false;
    let mut k: usize = 0;
    proof { assert(s@.subrange(0, s1.len() as int) =~= s1); }
    while k < m.tys.len()
        invariant
            k <= m.tys@.len(), grown(o, s@), grown(s1, s@), adt == has_adt(*m, t),
            row ==> exists|q: int| 0 <= q < k && (#[trigger] m.tys@[q]).id == t,
            forall|q: int| 0 <= q < k && (#[trigger] m.tys@[q]).id == t ==> kind_known(m.tys@[q].kind)
                && (m.tys@[q].kind is RigidTy && m.tys@[q].kind->RigidTy_0 is Adt ==> has_adt(*m, t)),
            forall|q: int, u: Ty| 0 <= q < k && (#[trigger] m.tys@[q]).id == t && #[trigger] kind_holds(m.tys@[q].kind, u) ==> (d@ + s@).contains(u),
        decreases m.tys.len() - k,
    {
        if m.tys[k].id == t {
            row = true;
            if let TyKind::RigidTy(RigidTy::Adt(..)) = &m.tys[k].kind { if !adt { return false; } }
            let ghost s0 = s@;
            let ok = add_kind(d, s, &m.tys[k].kind);
            if !ok { return false; }
            proof {
                assert(s@.subrange(0, o.len() as int) =~= s@.subrange(0, s0.len() as int).subrange(0, o.len() as int));
                assert(s@.subrange(0, s1.len() as int) =~= s@.subrange(0, s0.len() as int).subrange(0, s1.len() as int));
            }
            proof {
                assert forall|q: int, u: Ty| 0 <= q < k + 1 && (#[trigger] m.tys@[q]).id == t && #[trigger] kind_holds(m.tys@[q].kind, u)
                    implies (d@ + s@).contains(u) by { if q < k { lemma_grown(d@, s0, s@, u); } }
            }
        }
        k += 1;
    }
    proof {
        assert forall|u: Ty| row && #[trigger] holds(*m, t, u) implies (d@ + s@).contains(u) by {
            if exists|k: int| 0 <= k < m.adts@.len() && (#[trigger] m.adts@[k]).ty == t && field_of(m.adts@[k], u) { lemma_grown(d@, s1, s@, u); }
        }
    }
    row
}

/// The types reached so far: `ok` holds none that carries the Budget; `no` those found to (or not decided).
pub struct Seen { pub ok: Vec<Ty>, pub no: Vec<Ty> }

/// Walks what `t` is made of, one row of the type table per step at most. `false` proves that `t` does not carry the Budget.
fn budget_ty_x(m: &MirCrate, w: &mut Seen, t: Ty) -> (r: bool)
    requires clean(*m, old(w).ok@, old(w).ok@),
    ensures clean(*m, final(w).ok@, final(w).ok@), !r ==> !budget_ty(*m, t),
{
    if has_ty(&w.ok, t) {
        proof { assert forall|n: nat| !carries_n(*m, t, n) by { lemma_clean(*m, w.ok@, t, n); } }
        return false;
    }
    if has_ty(&w.no, t) { return true; }
    let mut s: Vec<Ty> = Vec::new();
    s.push(t);
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(), s@.len() > 0, s@[0] == t,
            clean(*m, w.ok@, w.ok@), clean(*m, s@.subrange(0, i as int), w.ok@ + s@),
        decreases m.tys.len() - i,
    {
        let ghost s0 = s@;
        // no more distinct known types than rows
        if i >= m.tys.len() { w.no.push(t); return true; }
        let u = s[i];
        if !add_parts(m, &w.ok, &mut s, u) { w.no.push(t); return true; }
        proof {
            assert(s@.subrange(0, s0.len() as int)[0] == s@[0]);
            assert(s@.subrange(0, s0.len() as int)[i as int] == s@[i as int]);
            assert forall|j: int| 0 <= j < i + 1 implies clean_at(*m, #[trigger] s@.subrange(0, i + 1)[j], w.ok@ + s@) by {
                if j < i {
                    assert(s@.subrange(0, s0.len() as int)[j] == s@[j]);
                    assert(clean_at(*m, s0.subrange(0, i as int)[j], w.ok@ + s0));
                    assert forall|x: Ty| #[trigger] holds(*m, s@[j], x) implies (w.ok@ + s@).contains(x) by { lemma_grown(w.ok@, s0, s@, x); }
                }
            }
        }
        i += 1;
    }
    let ghost ok0 = w.ok@;
    let ghost all = s@;
    proof {
        assert(all.subrange(0, i as int) =~= all);
        let c = ok0 + all;
        assert forall|j: int| 0 <= j < c.len() implies clean_at(*m, #[trigger] c[j], c) by {
            if j < ok0.len() {
                assert(clean_at(*m, ok0[j], ok0));
                assert forall|x: Ty| #[trigger] holds(*m, ok0[j], x) implies c.contains(x) by {
                    let q = choose|q: int| 0 <= q < ok0.len() && ok0[q] == x;
                    assert(c[q] == x);
                }
            } else { assert(clean_at(*m, all[j - ok0.len()], c)); }
        }
        assert(c[ok0.len() as int] == t);
        assert forall|n: nat| !carries_n(*m, t, n) by { lemma_clean(*m, c, t, n); }
    }
    w.ok.append(&mut s);
    false
}

/// `false` proves that `b` does not take the Budget.
pub fn budgeted_x(m: &MirCrate, w: &mut Seen, b: &Body) -> (r: bool)
    requires clean(*m, old(w).ok@, old(w).ok@),
    ensures clean(*m, final(w).ok@, final(w).ok@), !r ==> !budgeted(*m, *b),
{
    if b.arg_count >= b.locals.len() { return true; }
    let mut a: usize = 1;
    while a <= b.arg_count
        invariant
            1 <= a, b.arg_count < b.locals@.len(), clean(*m, w.ok@, w.ok@),
            forall|q: int| 1 <= q < a && q < b.locals@.len() ==> !budget_ty(*m, (#[trigger] b.locals@[q]).ty),
        decreases b.locals.len() - a,
    {
        if budget_ty_x(m, w, b.locals[a].ty) { return true; }
        a += 1;
    }
    false
}

fn has_root(rs: &Vec<Vec<u8>>, p: &Vec<u8>) -> (r: bool)
    ensures r ==> crate::rel::views(rs@).contains(p@),
{
    let mut k: usize = 0;
    while k < rs.len()
        decreases rs.len() - k,
    {
        if bytes_eq(rs[k].as_slice(), p.as_slice()) {
            proof { assert(crate::rel::views(rs@)[k as int] == p@); }
            return true;
        }
        k += 1;
    }
    false
}

pub fn is_lib(s: &Vec<u8>) -> (r: bool)
    ensures r ==> lib_crate(s@),
{
    let s = s.as_slice();
    bytes_eq(s, b"core") || bytes_eq(s, b"alloc") || bytes_eq(s, b"std") || bytes_eq(s, b"vstd") || bytes_eq(s, b"verus_builtin")
}

pub fn is_ghost(m: &MirCrate, i: usize) -> (r: bool)
    requires i < m.insts@.len(),
    ensures r ==> inst_ghost(*m, i as int),
{
    let mut k: usize = 0;
    while k < m.items.len()
        invariant i < m.insts@.len(),
        decreases m.items.len() - k,
    {
        if let Some(d) = &m.items[k].inst {
            if *d == m.insts[i].id && crate::lower_fn::x_item_ghost(m, k) {
                proof { assert(crate::rel::item_ghost(*m, k as int)); }
                return true;
            }
        }
        k += 1;
    }
    false
}

pub fn x_root_name(m: &MirCrate, i: usize) -> (r: &Vec<u8>)
    requires i < m.insts@.len(),
    ensures r@ == root_name(*m, i as int),
{
    let mut k: usize = 0;
    while k < m.items.len()
        invariant i < m.insts@.len(), k <= m.items@.len(), forall|q: int| 0 <= q < k ==> (#[trigger] m.items@[q]).inst != Some(m.insts@[i as int].id),
        decreases m.items.len() - k,
    {
        if let Some(d) = &m.items[k].inst { if *d == m.insts[i].id { return &m.insts[i].key; } }
        k += 1;
    }
    &m.insts[i].name
}

/// `r` is the root name of an instance of the dump outside the library crates: a generic fn's instance, and a trait impl's
/// `<krate::T as Tr>::f`, do not start with the crate's name, so a run that selects its roots by that prefix alone would
/// skip them with no line.
pub fn own_key(m: &MirCrate, r: &Vec<u8>) -> bool {
    let mut i: usize = 0;
    while i < m.insts.len()
        decreases m.insts.len() - i,
    {
        if m.insts[i].body.is_some() && !is_lib(&m.insts[i].krate) && bytes_eq(x_root_name(m, i).as_slice(), r.as_slice()) { return true; }
        i += 1;
    }
    false
}

/// An instance that takes the Budget and is no cost root; `None` proves `budget_covered`.
pub fn uncovered(m: &MirCrate, pol: &Policy) -> (r: Option<usize>)
    ensures
        r is None ==> budget_covered(*m, *pol),
        r matches Some(k) ==> k < m.insts@.len(),
{
    let mut w = Seen { ok: Vec::new(), no: Vec::new() };
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant
            i <= m.insts@.len(), clean(*m, w.ok@, w.ok@),
            forall|q: int| 0 <= q < i && #[trigger] budget_inst(*m, q) ==> crate::rel::views(pol.cost_roots@).contains(root_name(*m, q)),
        decreases m.insts.len() - i,
    {
        let hit = match &m.insts[i].body {
            Some(b) => !is_lib(&m.insts[i].krate) && budgeted_x(m, &mut w, b),
            None => false,
        };
        if hit && !is_ghost(m, i) && !has_root(&pol.cost_roots, x_root_name(m, i)) { return Some(i); }
        i += 1;
    }
    None
}

} // verus!
