//! The parser's building block: a syntactic category with its grammar (`y`, `wf`), a deterministic parsing function `p`
//! (proof device, not part of the claim), the proof that `p` finds exactly the trees of the grammar, and the code of `p`.
//! Lists, repetitions and optional clauses are proved once here for every category.
use crate::ast::*;
#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// The tokens from position `i` on.
pub open spec fn rest(t: Seq<Token>, i: int) -> Seq<STok> {
    toks(t).skip(i)
}

pub open spec fn starts(s: Seq<STok>, x: K) -> bool {
    s.len() > 0 && s[0] == Tok::<Name>::K(x)
}

pub trait Syn: Sized {
    type V;

    spec fn vw(self) -> Self::V;

    spec fn y(v: Self::V) -> Seq<STok>;

    spec fn wf(v: Self::V) -> bool;

    spec fn p(s: Seq<STok>) -> Option<(Self::V, Seq<STok>)>;

    /// The tokens that, coming right after a tree, could make the parser read on.
    spec fn ext(t: STok) -> bool;

    proof fn sound(s: Seq<STok>)
        ensures
            Self::p(s) matches Some((v, r)) ==> Self::wf(v) && s == Self::y(v) + r,
    ;

    proof fn complete(v: Self::V, r: Seq<STok>)
        requires
            Self::wf(v),
            r.len() > 0 ==> !Self::ext(r[0]),
        ensures
            Self::p(Self::y(v) + r) == Some((v, r)),
    ;

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>)
        requires
            i <= t@.len(),
        ensures
            match r {
                Some((v, j)) => i <= j <= t@.len() && Self::p(rest(t@, i as int)) == Some((v.vw(), rest(t@, j as int))),
                None => Self::p(rest(t@, i as int)) is None,
            },
    ;
}

/// A category that can be the element of a comma-separated list. No element starts with PRIMARY, UNIQUE, CHECK or FOREIGN, so a list
/// of columns ends before `, PRIMARY KEY (..)`.
pub trait ListSyn: Syn {
    proof fn list_laws(v: Self::V)
        ensures
            !Self::ext(Tok::K(K::Comma)),
            Self::wf(v) ==> Self::y(v).len() > 0 && !starts(Self::y(v), K::Primary) && !starts(Self::y(v), K::Unique) && !starts(Self::y(v), K::Check)
                && !starts(Self::y(v), K::Foreign),
    ;
}

/// A category whose items can follow each other without a separator.
pub trait CatSyn: Syn {
    spec fn begins(t: STok) -> bool;

    proof fn cat_laws(v: Self::V, t: STok)
        ensures
            Self::begins(t) ==> !Self::ext(t),
            Self::wf(v) ==> Self::y(v).len() > 0 && Self::begins(Self::y(v)[0]),
    ;

    fn begins_exec(t: &Token) -> (r: bool)
        ensures
            r == Self::begins(t@),
    ;
}

pub open spec fn more(s: Seq<STok>) -> bool {
    starts(s, K::Comma) && !(s.len() > 1 && (s[1] == Tok::<Name>::K(K::Primary) || s[1] == Tok::<Name>::K(K::Unique) || s[1] == Tok::<Name>::K(K::Check)
        || s[1] == Tok::<Name>::K(K::Foreign)))
}

pub open spec fn p_list<T: Syn>(acc: Seq<T::V>, s: Seq<STok>) -> Option<(Seq<T::V>, Seq<STok>)>
    decreases s.len(),
{
    match T::p(s) {
        None => None,
        Some((v, r)) => if r.len() <= s.len() && more(r) {
            p_list::<T>(acc.push(v), r.skip(1))
        } else {
            Some((acc.push(v), r))
        },
    }
}

pub open spec fn p_cat<T: CatSyn>(acc: Seq<T::V>, s: Seq<STok>) -> Option<(Seq<T::V>, Seq<STok>)>
    decreases s.len(),
{
    if s.len() > 0 && T::begins(s[0]) {
        match T::p(s) {
            None => None,
            Some((v, r)) => if r.len() < s.len() {
                p_cat::<T>(acc.push(v), r)
            } else {
                None
            },
        }
    } else {
        Some((acc, s))
    }
}

pub open spec fn p_opt<T: Syn>(kw: K, s: Seq<STok>) -> Option<(Option<T::V>, Seq<STok>)> {
    if starts(s, kw) {
        match T::p(s.skip(1)) {
            Some((v, r)) => Some((Some(v), r)),
            None => None,
        }
    } else {
        Some((None, s))
    }
}

/// `kw k2 list`, or nothing.
pub open spec fn p_optl<T: Syn>(kw: K, k2: K, s: Seq<STok>) -> Option<(Seq<T::V>, Seq<STok>)> {
    if starts(s, kw) {
        if starts(s.skip(1), k2) {
            p_list::<T>(Seq::empty(), s.skip(2))
        } else {
            None
        }
    } else {
        Some((Seq::empty(), s))
    }
}

pub open spec fn all_wf<T: Syn>(s: Seq<T::V>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> T::wf(#[trigger] s[i])
}

/// `f` is `T`'s grammar (the grammar's closures and `T::y` are different terms for the same function).
pub open spec fn is_y<T: Syn>(f: spec_fn(T::V) -> Seq<STok>) -> bool {
    forall|v: T::V| #[trigger] f(v) == T::y(v)
}

pub proof fn lemma_cons_skip(x: STok, s: Seq<STok>)
    ensures
        (seq![x] + s).skip(1) == s,
        (seq![x] + s)[0] == x,
        (seq![x] + s).len() == s.len() + 1,
{
    assert((seq![x] + s).skip(1) =~= s);
}

pub proof fn lemma_uncons(s: Seq<STok>)
    requires
        s.len() > 0,
    ensures
        s == seq![s[0]] + s.skip(1),
{
    assert(s =~= seq![s[0]] + s.skip(1));
}

pub proof fn lemma_assoc<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    ensures
        a + b + c == a + (b + c),
{
    assert(a + b + c =~= a + (b + c));
}

// ---- lists ----

proof fn lemma_list_push<V>(s: Seq<V>, v: V, f: spec_fn(V) -> Seq<STok>)
    requires
        s.len() > 0,
    ensures
        y_list(s.push(v), f) == y_list(s, f) + (k(K::Comma) + f(v)),
    decreases s.len(),
{
    reveal_with_fuel(y_list, 2);
    assert(s.push(v).skip(1) =~= s.skip(1).push(v));
    if s.len() == 1 {
        assert(y_list(s.push(v), f) =~= y_list(s, f) + (k(K::Comma) + f(v)));
    } else {
        lemma_list_push(s.skip(1), v, f);
        assert(y_list(s.push(v), f) =~= y_list(s, f) + (k(K::Comma) + f(v)));
    }
}

/// What is read so far, as the text before the next element.
pub open spec fn y_acc<V>(s: Seq<V>, f: spec_fn(V) -> Seq<STok>) -> Seq<STok> {
    if s.len() == 0 {
        Seq::empty()
    } else {
        y_list(s, f) + k(K::Comma)
    }
}

pub proof fn lemma_list_sound<T: ListSyn>(acc: Seq<T::V>, s: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
        all_wf::<T>(acc),
    ensures
        p_list::<T>(acc, s) matches Some((vs, r)) ==> all_wf::<T>(vs) && vs.len() > 0 && y_acc(acc, f) + s == y_list(vs, f) + r,
    decreases s.len(),
{
    T::sound(s);
    if let Some((v, r)) = T::p(s) {
        let a2 = acc.push(v);
        assert(y_acc(acc, f) + s =~= y_list(a2, f) + r) by {
            assert(f(v) == T::y(v));
            if acc.len() > 0 {
                lemma_list_push(acc, v, f);
            } else {
                assert(a2 =~= seq![v]);
            }
        }
        if r.len() <= s.len() && more(r) {
            lemma_uncons(r);
            assert(y_acc(a2, f) + r.skip(1) =~= y_list(a2, f) + r);
            lemma_list_sound::<T>(a2, r.skip(1), f);
        }
    }
}

pub proof fn lemma_list_complete<T: ListSyn>(acc: Seq<T::V>, vs: Seq<T::V>, r: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
        all_wf::<T>(vs),
        vs.len() > 0,
        !more(r),
        r.len() > 0 ==> !T::ext(r[0]),
    ensures
        p_list::<T>(acc, y_list(vs, f) + r) == Some((acc + vs, r)),
    decreases vs.len(),
{
    let v = vs[0];
    let s = y_list(vs, f) + r;
    assert(f(v) == T::y(v));
    T::list_laws(v);
    if vs.len() == 1 {
        T::complete(v, r);
        assert(acc.push(v) =~= acc + vs);
    } else {
        let w = vs.skip(1);
        let t = y_list(w, f) + r;
        let u = k(K::Comma) + t;
        assert(s =~= T::y(v) + u);
        T::complete(v, u);
        T::list_laws(w[0]);
        assert(f(w[0]) == T::y(w[0]));
        assert(T::wf(w[0]));
        assert(u.skip(1) =~= t);
        assert(u[1] == T::y(w[0])[0]);
        assert(more(u));
        assert(all_wf::<T>(w)) by {
            assert forall|i: int| 0 <= i < w.len() implies T::wf(#[trigger] w[i]) by {
                assert(T::wf(vs[i + 1]));
            }
        }
        lemma_list_complete::<T>(acc.push(v), w, r, f);
        assert(acc.push(v) + w =~= acc + vs);
    }
}

proof fn lemma_cat_push<V>(s: Seq<V>, v: V, f: spec_fn(V) -> Seq<STok>)
    ensures
        y_cat(s.push(v), f) == y_cat(s, f) + f(v),
    decreases s.len(),
{
    reveal_with_fuel(y_cat, 2);
    if s.len() == 0 {
        assert(y_cat(s.push(v), f) =~= f(v));
        assert(y_cat(s, f) + f(v) =~= f(v));
    } else {
        assert(s.push(v).skip(1) =~= s.skip(1).push(v));
        lemma_cat_push(s.skip(1), v, f);
        assert(y_cat(s.push(v), f) =~= y_cat(s, f) + f(v));
    }
}

pub proof fn lemma_cat_sound<T: CatSyn>(acc: Seq<T::V>, s: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
        all_wf::<T>(acc),
    ensures
        p_cat::<T>(acc, s) matches Some((vs, r)) ==> all_wf::<T>(vs) && y_cat(acc, f) + s == y_cat(vs, f) + r,
    decreases s.len(),
{
    if s.len() > 0 && T::begins(s[0]) {
        T::sound(s);
        if let Some((v, r)) = T::p(s) {
            if r.len() < s.len() {
                lemma_cat_push(acc, v, f);
                assert(f(v) == T::y(v));
                lemma_cat_sound::<T>(acc.push(v), r, f);
                assert(y_cat(acc, f) + s =~= y_cat(acc.push(v), f) + r);
            }
        }
    }
}

pub proof fn lemma_cat_complete<T: CatSyn>(acc: Seq<T::V>, vs: Seq<T::V>, r: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
        all_wf::<T>(vs),
        r.len() > 0 ==> !T::ext(r[0]) && !T::begins(r[0]),
    ensures
        p_cat::<T>(acc, y_cat(vs, f) + r) == Some((acc + vs, r)),
    decreases vs.len(),
{
    if vs.len() == 0 {
        assert(y_cat(vs, f) + r =~= r);
        assert(acc + vs =~= acc);
    } else {
        let v = vs[0];
        let w = vs.skip(1);
        let t = y_cat(w, f) + r;
        assert(f(v) == T::y(v));
        assert(y_cat(vs, f) + r =~= T::y(v) + t);
        T::cat_laws(v, t[0]);
        if w.len() > 0 {
            T::cat_laws(w[0], t[0]);
            assert(f(w[0]) == T::y(w[0]));
            assert(T::wf(vs[1]));
            assert(t[0] == T::y(w[0])[0]);
        } else {
            assert(t =~= r);
        }
        T::complete(v, t);
        assert(all_wf::<T>(w)) by {
            assert forall|i: int| 0 <= i < w.len() implies T::wf(#[trigger] w[i]) by {
                assert(T::wf(vs[i + 1]));
            }
        }
        lemma_cat_complete::<T>(acc.push(v), w, r, f);
        assert(acc.push(v) + w =~= acc + vs);
    }
}

pub proof fn lemma_opt_sound<T: Syn>(kw: K, s: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
    ensures
        p_opt::<T>(kw, s) matches Some((o, r)) ==> (o matches Some(v) ==> T::wf(v)) && s == y_opt(k(kw), o, f) + r,
{
    if starts(s, kw) {
        T::sound(s.skip(1));
        if let Some((v, r)) = T::p(s.skip(1)) {
            lemma_uncons(s);
            assert(f(v) == T::y(v));
            assert(s =~= y_opt(k(kw), Some(v), f) + r);
        }
    } else {
        assert(s =~= y_opt::<T::V>(k(kw), None, f) + s);
    }
}

pub proof fn lemma_opt_complete<T: Syn>(kw: K, o: Option<T::V>, r: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
        o matches Some(v) ==> T::wf(v),
        r.len() > 0 ==> !T::ext(r[0]),
        !starts(r, kw),
    ensures
        p_opt::<T>(kw, y_opt(k(kw), o, f) + r) == Some((o, r)),
{
    match o {
        Some(v) => {
            assert(f(v) == T::y(v));
            lemma_assoc(k(kw), T::y(v), r);
            lemma_cons_skip(Tok::K(kw), T::y(v) + r);
            T::complete(v, r);
        },
        None => {
            assert(y_opt(k(kw), o, f) + r =~= r);
        },
    }
}

pub proof fn lemma_optl_sound<T: ListSyn>(kw: K, k2: K, s: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
    ensures
        p_optl::<T>(kw, k2, s) matches Some((vs, r)) ==> all_wf::<T>(vs) && s == y_optl(seq![Tok::K(kw), Tok::K(k2)], vs, f) + r,
{
    if starts(s, kw) {
        if starts(s.skip(1), k2) {
            lemma_list_sound::<T>(Seq::empty(), s.skip(2), f);
            if let Some((vs, r)) = p_list::<T>(Seq::empty(), s.skip(2)) {
                assert(y_acc(Seq::<T::V>::empty(), f) + s.skip(2) =~= s.skip(2));
                assert(s =~= seq![Tok::K(kw), Tok::K(k2)] + s.skip(2));
                lemma_assoc(seq![Tok::K(kw), Tok::K(k2)], y_list(vs, f), r);
            }
        }
    } else {
        assert(s =~= y_optl::<T::V>(seq![Tok::K(kw), Tok::K(k2)], Seq::empty(), f) + s);
    }
}

pub proof fn lemma_optl_complete<T: ListSyn>(kw: K, k2: K, vs: Seq<T::V>, r: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
        all_wf::<T>(vs),
        !more(r),
        r.len() > 0 ==> !T::ext(r[0]),
        !starts(r, kw),
    ensures
        p_optl::<T>(kw, k2, y_optl(seq![Tok::K(kw), Tok::K(k2)], vs, f) + r) == Some((vs, r)),
{
    let s = y_optl(seq![Tok::K(kw), Tok::K(k2)], vs, f) + r;
    if vs.len() == 0 {
        assert(s =~= r);
        assert(vs =~= Seq::empty());
    } else {
        assert(s.skip(2) =~= y_list(vs, f) + r);
        lemma_list_complete::<T>(Seq::empty(), vs, r, f);
        assert(Seq::<T::V>::empty() + vs =~= vs);
    }
}

/// A whole list, from an empty accumulator.
pub proof fn lemma_list0_sound<T: ListSyn>(s: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
    ensures
        p_list::<T>(Seq::empty(), s) matches Some((vs, r)) ==> all_wf::<T>(vs) && vs.len() > 0 && s == y_list(vs, f) + r,
{
    lemma_list_sound::<T>(Seq::empty(), s, f);
    assert(y_acc(Seq::<T::V>::empty(), f) + s =~= s);
}

pub proof fn lemma_list0_complete<T: ListSyn>(vs: Seq<T::V>, r: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
        all_wf::<T>(vs),
        vs.len() > 0,
        !more(r),
        r.len() > 0 ==> !T::ext(r[0]),
    ensures
        p_list::<T>(Seq::empty(), y_list(vs, f) + r) == Some((vs, r)),
{
    lemma_list_complete::<T>(Seq::empty(), vs, r, f);
    assert(Seq::<T::V>::empty() + vs =~= vs);
}

// ---- code ----

pub open spec fn vws<T: Syn>(s: Seq<T>) -> Seq<T::V> {
    s.map_values(|v: T| v.vw())
}

pub proof fn lemma_vws_push<T: Syn>(s: Seq<T>, v: T)
    ensures
        vws(s.push(v)) == vws(s).push(v.vw()),
{
    assert(vws(s.push(v)) =~= vws(s).push(v.vw()));
}

pub broadcast proof fn lemma_rest(t: Seq<Token>, i: int, n: int)
    requires
        0 <= i,
        0 <= n,
        i + n <= t.len(),
    ensures
        #[trigger] rest(t, i).skip(n) == rest(t, i + n),
{
    assert(rest(t, i).skip(n) =~= rest(t, i + n));
}

pub broadcast proof fn lemma_rest_at(t: Seq<Token>, i: int, n: int)
    requires
        0 <= i <= t.len(),
        0 <= n < t.len() - i,
    ensures
        #[trigger] rest(t, i)[n] == t[i + n]@,
{
}

pub broadcast proof fn lemma_rest_len(t: Seq<Token>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        #[trigger] rest(t, i).len() == t.len() - i,
{
}

pub broadcast group group_rest {
    lemma_rest,
    lemma_rest_at,
    lemma_rest_len,
}

pub fn at(t: &Vec<Token>, i: usize, x: K) -> (r: bool)
    requires
        i <= t@.len(),
    ensures
        r == starts(rest(t@, i as int), x),
        r ==> i < t@.len() <= usize::MAX,
{
    broadcast use group_rest;

    if i < t.len() {
        assert(rest(t@, i as int)[0] == t@[i as int]@);
        match &t[i] {
            Tok::K(y) => *y == x,
            _ => false,
        }
    } else {
        false
    }
}

fn more_exec(t: &Vec<Token>, i: usize) -> (r: bool)
    requires
        i <= t@.len(),
    ensures
        r == more(rest(t@, i as int)),
        r ==> i < t@.len() <= usize::MAX,
{
    broadcast use group_rest;

    if !at(t, i, K::Comma) {
        return false;
    }
    assert(rest(t@, i as int).skip(1) == rest(t@, i + 1));
    !at(t, i + 1, K::Primary) && !at(t, i + 1, K::Unique) && !at(t, i + 1, K::Check) && !at(t, i + 1, K::Foreign)
}

pub fn parse_list<T: ListSyn>(t: &Vec<Token>, i: usize) -> (r: Option<(Vec<T>, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_list::<T>(Seq::empty(), rest(t@, i as int)) == Some(
                (vws(v@), rest(t@, j as int)),
            ),
            None => p_list::<T>(Seq::empty(), rest(t@, i as int)) is None,
        },
{
    broadcast use group_rest;

    let mut out: Vec<T> = Vec::new();
    let mut j = i;
    assert(vws(out@) =~= Seq::empty());
    loop
        invariant
            i <= j <= t@.len(),
            p_list::<T>(Seq::empty(), rest(t@, i as int)) == p_list::<T>(vws(out@), rest(t@, j as int)),
        decreases t@.len() - j,
    {
        match T::parse(t, j) {
            None => return None,
            Some((v, q)) => {
                proof {
                    lemma_vws_push(out@, v);
                }
                out.push(v);
                assert(rest(t@, q as int).len() <= rest(t@, j as int).len());
                if more_exec(t, q) {
                    assert(rest(t@, q as int).skip(1) == rest(t@, q + 1));
                    j = q + 1;
                } else {
                    return Some((out, q));
                }
            },
        }
    }
}

pub fn parse_cat<T: CatSyn>(t: &Vec<Token>, i: usize) -> (r: Option<(Vec<T>, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_cat::<T>(Seq::empty(), rest(t@, i as int)) == Some(
                (vws(v@), rest(t@, j as int)),
            ),
            None => p_cat::<T>(Seq::empty(), rest(t@, i as int)) is None,
        },
{
    broadcast use group_rest;

    let mut out: Vec<T> = Vec::new();
    let mut j = i;
    assert(vws(out@) =~= Seq::empty());
    while j < t.len() && T::begins_exec(&t[j])
        invariant
            i <= j <= t@.len(),
            p_cat::<T>(Seq::empty(), rest(t@, i as int)) == p_cat::<T>(vws(out@), rest(t@, j as int)),
        ensures
            j < t@.len() ==> !T::begins(t@[j as int]@),
        decreases t@.len() - j,
    {
        match T::parse(t, j) {
            None => return None,
            Some((v, q)) => {
                if q <= j {
                    return None;
                }
                proof {
                    lemma_vws_push(out@, v);
                }
                out.push(v);
                j = q;
            },
        }
    }
    Some((out, j))
}

pub open spec fn ovw<T: Syn>(o: Option<T>) -> Option<T::V> {
    match o {
        Some(v) => Some(v.vw()),
        None => None,
    }
}

pub fn parse_opt<T: Syn>(kw: K, t: &Vec<Token>, i: usize) -> (r: Option<(Option<T>, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_opt::<T>(kw, rest(t@, i as int)) == Some((ovw(v), rest(t@, j as int))),
            None => p_opt::<T>(kw, rest(t@, i as int)) is None,
        },
{
    broadcast use group_rest;

    if at(t, i, kw) {
        match T::parse(t, i + 1) {
            Some((v, j)) => Some((Some(v), j)),
            None => None,
        }
    } else {
        Some((None, i))
    }
}

pub fn parse_optl<T: ListSyn>(kw: K, k2: K, t: &Vec<Token>, i: usize) -> (r: Option<(Vec<T>, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_optl::<T>(kw, k2, rest(t@, i as int)) == Some((vws(v@), rest(t@, j as int))),
            None => p_optl::<T>(kw, k2, rest(t@, i as int)) is None,
        },
{
    broadcast use group_rest;

    if at(t, i, kw) {
        if at(t, i + 1, k2) {
            parse_list::<T>(t, i + 2)
        } else {
            None
        }
    } else {
        let out: Vec<T> = Vec::new();
        assert(vws(out@) =~= Seq::empty());
        Some((out, i))
    }
}

} // verus!
