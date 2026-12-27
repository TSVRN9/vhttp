//! The statement parser, category by category, and the proof that it decides `grammar::says`.
use crate::ast::*;
use crate::fold::*;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::lex::*;
#[cfg(verus_only)]
use crate::parse_expr::*;
use crate::syn::*;
use crate::val::copy_bytes;
use vstd::prelude::*;

verus! {

broadcast use group_rest;

// ---- small categories ----

pub open spec fn p_name(s: Seq<STok>) -> Option<(Name, Seq<STok>)> {
    if s.len() > 0 && s[0] is Id {
        Some((s[0]->Id_0, s.skip(1)))
    } else {
        None
    }
}

impl Syn for Vec<u8> {
    type V = Name;

    open spec fn vw(self) -> Name {
        self@
    }

    open spec fn y(v: Name) -> Seq<STok> {
        y_name(v)
    }

    open spec fn wf(v: Name) -> bool {
        true
    }

    open spec fn p(s: Seq<STok>) -> Option<(Name, Seq<STok>)> {
        p_name(s)
    }

    open spec fn ext(t: STok) -> bool {
        false
    }

    proof fn sound(s: Seq<STok>) {
        if s.len() > 0 {
            lemma_uncons(s);
        }
    }

    proof fn complete(v: Name, r: Seq<STok>) {
        lemma_cons_skip(Tok::Id(v), r);
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        if i < t.len() {
            assert(rest(t@, i as int)[0] == t@[i as int]@);
            if let Tok::Id(n) = &t[i] {
                return Some((copy_bytes(n.as_slice()), i + 1));
            }
        }
        None
    }
}

impl ListSyn for Vec<u8> {
    proof fn list_laws(v: Name) {
    }
}

/// `name`, and `. name` when a dot follows.
pub open spec fn p_colref(s: Seq<STok>) -> Option<(SColRef, Seq<STok>)> {
    match p_name(s) {
        Some((a, r)) => if starts(r, K::Dot) {
            match p_name(r.skip(1)) {
                Some((b, u)) => Some((SColRef { table: Some(a), name: b }, u)),
                None => None,
            }
        } else {
            Some((SColRef { table: None, name: a }, r))
        },
        None => None,
    }
}

impl Syn for ColRef {
    type V = SColRef;

    open spec fn vw(self) -> SColRef {
        self@
    }

    open spec fn y(v: SColRef) -> Seq<STok> {
        y_colref(v)
    }

    open spec fn wf(v: SColRef) -> bool {
        true
    }

    open spec fn p(s: Seq<STok>) -> Option<(SColRef, Seq<STok>)> {
        p_colref(s)
    }

    open spec fn ext(t: STok) -> bool {
        t == Tok::<Name>::K(K::Dot)
    }

    proof fn sound(s: Seq<STok>) {
        if let Some((v, u)) = p_colref(s) {
            if v.table is Some {
                assert(s.skip(1)[0] == s[1]);
                assert(s.skip(1).skip(1)[0] == s[2]);
            }
            assert(s =~= y_colref(v) + u);
        }
    }

    proof fn complete(v: SColRef, r: Seq<STok>) {
        let s = y_colref(v) + r;
        if v.table is Some {
            assert(s.skip(1)[0] == s[1]);
            assert(s.skip(1).skip(1)[0] == s[2]);
            assert(s.skip(1).skip(1).skip(1) =~= r);
        } else {
            assert(s.skip(1) =~= r);
        }
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        let (a, j) = match <Vec<u8> as Syn>::parse(t, i) {
            Some(x) => x,
            None => return None,
        };
        if at(t, j, K::Dot) {
            match <Vec<u8> as Syn>::parse(t, j + 1) {
                Some((b, q)) => Some((ColRef { table: Some(a), name: b }, q)),
                None => None,
            }
        } else {
            Some((ColRef { table: None, name: a }, j))
        }
    }
}

impl ListSyn for ColRef {
    proof fn list_laws(v: SColRef) {
    }
}

pub open spec fn p_con(s: Seq<STok>) -> Option<(ColCon, Seq<STok>)> {
    if starts(s, K::Not) && starts(s.skip(1), K::Null) {
        Some((ColCon::NotNull, s.skip(2)))
    } else if starts(s, K::Primary) && starts(s.skip(1), K::Key) {
        Some((ColCon::PrimaryKey, s.skip(2)))
    } else if starts(s, K::Unique) {
        Some((ColCon::Unique, s.skip(1)))
    } else {
        None
    }
}

impl Syn for ColCon {
    type V = ColCon;

    open spec fn vw(self) -> ColCon {
        self
    }

    open spec fn y(v: ColCon) -> Seq<STok> {
        y_con(v)
    }

    open spec fn wf(v: ColCon) -> bool {
        true
    }

    open spec fn p(s: Seq<STok>) -> Option<(ColCon, Seq<STok>)> {
        p_con(s)
    }

    open spec fn ext(t: STok) -> bool {
        false
    }

    proof fn sound(s: Seq<STok>) {
        if let Some((v, r)) = p_con(s) {
            if v != ColCon::Unique {
                assert(s.skip(1)[0] == s[1]);
            }
            assert(s =~= y_con(v) + r);
        }
    }

    proof fn complete(v: ColCon, r: Seq<STok>) {
        let s = y_con(v) + r;
        if v == ColCon::Unique {
            assert(s.skip(1) =~= r);
        } else {
            assert(s.skip(1)[0] == s[1]);
            assert(s.skip(2) =~= r);
        }
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        assert(rest(t@, i as int).skip(1) == rest(t@, i + 1) || i == t@.len());
        if at(t, i, K::Not) {
            if at(t, i + 1, K::Null) {
                return Some((ColCon::NotNull, i + 2));
            }
        } else if at(t, i, K::Primary) {
            if at(t, i + 1, K::Key) {
                return Some((ColCon::PrimaryKey, i + 2));
            }
        } else if at(t, i, K::Unique) {
            return Some((ColCon::Unique, i + 1));
        }
        None
    }
}

impl CatSyn for ColCon {
    open spec fn begins(t: STok) -> bool {
        t == Tok::<Name>::K(K::Not) || t == Tok::<Name>::K(K::Primary) || t == Tok::<Name>::K(K::Unique)
    }

    proof fn cat_laws(v: ColCon, t: STok) {
    }

    fn begins_exec(t: &Token) -> (r: bool) {
        match t {
            Tok::K(K::Not) | Tok::K(K::Primary) | Tok::K(K::Unique) => true,
            _ => false,
        }
    }
}

/// What comes after a foreign key's columns.
pub open spec fn p_ondel(s: Seq<STok>) -> Option<(Option<FkAct>, Seq<STok>)> {
    if !starts(s, K::On) {
        Some((None, s))
    } else if s.len() > 3 && s.take(4) == y_ondel(Some(FkAct::Keep)) {
        Some((Some(FkAct::Keep), s.skip(4)))
    } else if s.len() > 3 && s.take(4) == y_ondel(Some(FkAct::SetNull)) {
        Some((Some(FkAct::SetNull), s.skip(4)))
    } else if s.len() > 2 && s.take(3) == y_ondel(Some(FkAct::Cascade)) {
        Some((Some(FkAct::Cascade), s.skip(3)))
    } else {
        None
    }
}

proof fn lemma_ondel_sound(s: Seq<STok>)
    ensures
        p_ondel(s) matches Some((a, r)) ==> s == y_ondel(a) + r,
{
    if let Some((a, r)) = p_ondel(s) {
        assert(s =~= y_ondel(a) + r);
    }
}

proof fn lemma_ondel_complete(a: Option<FkAct>, r: Seq<STok>)
    requires
        !starts(r, K::On),
    ensures
        p_ondel(y_ondel(a) + r) == Some((a, r)),
{
    let s = y_ondel(a) + r;
    if let Some(x) = a {
        let y = y_ondel(a);
        assert(s[0] == y[0]);
        assert(s.take(y.len() as int) =~= y);
        assert(s.skip(y.len() as int) =~= r);
        if x is Cascade {
            assert(s[2] == Tok::Id(w_cascade()));
            lemma_words();
            if s.len() > 3 {
                assert(s.take(4)[2] == s[2]);
                assert(y_ondel(Some(FkAct::Keep))[2] == Tok::Id(w_no()));
                assert(y_ondel(Some(FkAct::SetNull))[2] == Tok::<Name>::K(K::Set));
            }
        } else if x is SetNull {
            assert(y_ondel(Some(FkAct::Keep))[2] == Tok::Id(w_no()));
            assert(y[2] == Tok::<Name>::K(K::Set));
        }
    } else {
        assert(s =~= r);
    }
}

proof fn lemma_words()
    ensures
        w_cascade() != w_no(),
{
    reveal_strlit("cascade");
    reveal_strlit("no");
    assert(w_cascade().len() == 7);
    assert(w_no().len() == 2);
}

fn parse_ondel(t: &Vec<Token>, i: usize) -> (r: Option<(Option<FkAct>, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((a, j)) => i <= j <= t@.len() && p_ondel(rest(t@, i as int)) == Some((a, rest(t@, j as int))),
            None => p_ondel(rest(t@, i as int)) is None,
        },
{
    let ghost s = rest(t@, i as int);
    if !at(t, i, K::On) {
        return Some((None, i));
    }
    let n = t.len() - i;
    proof {
        assert forall|k: int| 0 <= k < n implies s[k] == t@[i + k]@ by {
        }
        assert forall|a: FkAct| #![trigger y_ondel(Some(a))] n > 3 && s.take(4) == y_ondel(Some(a)) implies s[1] == y_ondel(Some(a))[1] && s[2] == y_ondel(Some(a))[2] && s[3] == y_ondel(Some(a))[3] by {
            assert(s.take(4)[1] == s[1] && s.take(4)[2] == s[2] && s.take(4)[3] == s[3]);
        }
        if n > 2 && s.take(3) == y_ondel(Some(FkAct::Cascade)) {
            assert(s.take(3)[1] == s[1] && s.take(3)[2] == s[2]);
        }
    }
    if !at(t, i + 1, K::Delete) {
        return None;
    }
    if word_at(t, i + 2, b"cascade") {
        proof {
            lemma_words();
            assert(s.take(3) =~= y_ondel(Some(FkAct::Cascade)));
            assert(s.skip(3) == rest(t@, i + 3));
        }
        return Some((Some(FkAct::Cascade), i + 3));
    }
    if at(t, i + 2, K::Set) && at(t, i + 3, K::Null) {
        assert(s.take(4) =~= y_ondel(Some(FkAct::SetNull)));
        assert(s.skip(4) == rest(t@, i + 4));
        return Some((Some(FkAct::SetNull), i + 4));
    }
    if word_at(t, i + 2, b"no") && word_at(t, i + 3, b"action") {
        assert(s.take(4) =~= y_ondel(Some(FkAct::Keep)));
        assert(s.skip(4) == rest(t@, i + 4));
        return Some((Some(FkAct::Keep), i + 4));
    }
    None
}

/// The names of the columns, or none.
pub open spec fn p_fkcols(s: Seq<STok>) -> Option<(Seq<Name>, Seq<STok>)> {
    if starts(s, K::LParen) {
        p_paren::<Vec<u8>>(s)
    } else {
        Some((Seq::empty(), s))
    }
}

pub open spec fn p_fk(s: Seq<STok>) -> Option<(SFk, Seq<STok>)> {
    if starts(s, K::References) && s.len() > 1 && s[1] is Id {
        match p_fkcols(s.skip(2)) {
            Some((cols, r)) => match p_ondel(r) {
                Some((act, u)) => Some((SFk { table: s[1]->Id_0, cols, act }, u)),
                None => None,
            },
            None => None,
        }
    } else {
        None
    }
}

impl Syn for Fk {
    type V = SFk;

    open spec fn vw(self) -> SFk {
        self@
    }

    open spec fn y(v: SFk) -> Seq<STok> {
        y_fk(v)
    }

    open spec fn wf(v: SFk) -> bool {
        true
    }

    open spec fn p(s: Seq<STok>) -> Option<(SFk, Seq<STok>)> {
        p_fk(s)
    }

    open spec fn ext(t: STok) -> bool {
        t == Tok::<Name>::K(K::LParen) || t == Tok::<Name>::K(K::On)
    }

    proof fn sound(s: Seq<STok>) {
        hide(p_paren);
        hide(p_ondel);
        hide(y_ondel);
        if let Some((v, r)) = p_fk(s) {
            let g = seq![s[0], s[1]];
            let u = s.skip(2);
            let w = (p_fkcols(u)->0).1;
            let c = if v.cols.len() == 0 { Seq::empty() } else { y_names(v.cols) };
            assert(s =~= g + u);
            lemma_ondel_sound(w);
            if starts(u, K::LParen) {
                lemma_paren_sound::<Vec<u8>>(u, |n: Name| y_name(n));
            } else {
                assert(u =~= c + u);
            }
            assert(u == c + w);
            lemma_assoc(c, y_ondel(v.act), r);
            lemma_assoc(g, c + y_ondel(v.act), r);
        }
    }

    proof fn complete(v: SFk, r: Seq<STok>) {
        hide(p_paren);
        hide(p_ondel);
        let s = y_fk(v) + r;
        let d = y_ondel(v.act);
        assert(s[0] == y_fk(v)[0] && s[1] == y_fk(v)[1]);
        lemma_ondel_complete(v.act, r);
        assert(!starts(d + r, K::LParen)) by {
            if d.len() > 0 {
                assert((d + r)[0] == d[0]);
            } else {
                assert(d + r =~= r);
            }
        }
        if v.cols.len() == 0 {
            assert(s.skip(2) =~= d + r);
            assert(v.cols =~= Seq::empty());
        } else {
            assert(s.skip(2) =~= y_names(v.cols) + (d + r));
            lemma_paren_complete::<Vec<u8>>(v.cols, d + r, |n: Name| y_name(n));
            assert(s.skip(2)[0] == y_names(v.cols)[0]);
        }
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        hide(p_paren);
        hide(p_ondel);
        if !at(t, i, K::References) || t.len() - i < 2 {
            return None;
        }
        let ghost s = rest(t@, i as int);
        assert(s[1] == t@[i + 1]@);
        assert(s.skip(2) == rest(t@, i + 2));
        let table = match &t[i + 1] {
            Tok::Id(n) => copy_bytes(n.as_slice()),
            _ => return None,
        };
        let (cols, j) = if at(t, i + 2, K::LParen) {
            match parse_paren::<Vec<u8>>(t, i + 2) {
                Some((cols, j)) => {
                    assert(vws(cols@) =~= names(cols@));
                    (cols, j)
                },
                None => return None,
            }
        } else {
            let cols: Vec<Vec<u8>> = Vec::new();
            assert(names(cols@) =~= Seq::empty());
            (cols, i + 2)
        };
        match parse_ondel(t, j) {
            Some((act, q)) => Some((Fk { table, cols, act }, q)),
            None => None,
        }
    }
}

pub open spec fn p_colitem(s: Seq<STok>) -> Option<(SColItem, Seq<STok>)> {
    if starts(s, K::Check) {
        match p_check(s.skip(1)) {
            Some((e, r)) => Some((SColItem::Check(e), r)),
            None => None,
        }
    } else if starts(s, K::References) {
        match p_fk(s) {
            Some((f, r)) => Some((SColItem::Refs(f), r)),
            None => None,
        }
    } else {
        match p_con(s) {
            Some((c, r)) => Some((SColItem::Is(c), r)),
            None => None,
        }
    }
}

/// `(e)`
pub open spec fn p_check(s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    match p_paren::<PExpr>(s) {
        Some((es, r)) => if es.len() == 1 {
            Some((es[0], r))
        } else {
            None
        },
        None => None,
    }
}

proof fn lemma_check_sound(s: Seq<STok>)
    ensures
        p_check(s) matches Some((e, r)) ==> wf_expr(e) && s == y_tuple(seq![e]) + r,
{
    hide(p_paren);
    lemma_paren_sound::<PExpr>(s, |e: SExpr| y_expr(e));
    if let Some((es, r)) = p_paren::<PExpr>(s) {
        if es.len() == 1 {
            assert(PExpr::wf(es[0]));
            assert(es =~= seq![es[0]]);
        }
    }
}

proof fn lemma_check_complete(e: SExpr, r: Seq<STok>)
    requires
        wf_expr(e),
    ensures
        p_check(y_tuple(seq![e]) + r) == Some((e, r)),
{
    hide(p_paren);
    let v = seq![e];
    assert(all_wf::<PExpr>(v)) by {
        assert forall|i: int| 0 <= i < v.len() implies PExpr::wf(#[trigger] v[i]) by {
            assert(v[i] == e);
        }
    }
    lemma_paren_complete::<PExpr>(v, r, |e: SExpr| y_expr(e));
}

fn parse_check(t: &Vec<Token>, i: usize) -> (r: Option<(PExpr, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((e, j)) => i <= j <= t@.len() && p_check(rest(t@, i as int)) == Some((ev(e), rest(t@, j as int))),
            None => p_check(rest(t@, i as int)) is None,
        },
{
    hide(p_paren);
    match parse_paren::<PExpr>(t, i) {
        Some((mut es, j)) => {
            assert(vws(es@).len() == es@.len());
            if es.len() != 1 {
                return None;
            }
            assert(vws(es@)[0] == ev(es@[0]));
            match es.pop() {
                Some(e) => Some((e, j)),
                None => None,
            }
        },
        None => None,
    }
}

impl Syn for ColItem {
    type V = SColItem;

    open spec fn vw(self) -> SColItem {
        self@
    }

    open spec fn y(v: SColItem) -> Seq<STok> {
        y_colitem(v)
    }

    open spec fn wf(v: SColItem) -> bool {
        wf_colitem(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(SColItem, Seq<STok>)> {
        p_colitem(s)
    }

    open spec fn ext(t: STok) -> bool {
        t == Tok::<Name>::K(K::LParen) || t == Tok::<Name>::K(K::On)
    }

    proof fn sound(s: Seq<STok>) {
        hide(p_check);
        hide(p_con);
        hide(y_con);
        hide(y_tuple);
        hide(p_fk);
        hide(y_fk);
        ColCon::sound(s);
        Fk::sound(s);
        if starts(s, K::Check) {
            lemma_check_sound(s.skip(1));
            lemma_uncons(s);
            if let Some((e, r)) = p_check(s.skip(1)) {
                lemma_assoc(k(K::Check), y_tuple(seq![e]), r);
            }
        }
    }

    proof fn complete(v: SColItem, r: Seq<STok>) {
        hide(p_check);
        hide(y_tuple);
        match v {
            SColItem::Is(c) => {
                ColCon::complete(c, r);
                assert((y_con(c) + r)[0] == y_con(c)[0]);
            },
            SColItem::Check(e) => {
                lemma_check_complete(e, r);
                assert((y_colitem(v) + r).skip(1) =~= y_tuple(seq![e]) + r);
            },
            SColItem::Refs(f) => {
                Fk::complete(f, r);
                assert((y_fk(f) + r)[0] == y_fk(f)[0]);
            },
        }
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        hide(p_check);
        hide(p_con);
        if at(t, i, K::Check) {
            match parse_check(t, i + 1) {
                Some((e, j)) => Some((ColItem::Check(e), j)),
                None => None,
            }
        } else if at(t, i, K::References) {
            match Fk::parse(t, i) {
                Some((f, j)) => Some((ColItem::Refs(f), j)),
                None => None,
            }
        } else {
            match ColCon::parse(t, i) {
                Some((c, j)) => Some((ColItem::Is(c), j)),
                None => None,
            }
        }
    }
}

impl CatSyn for ColItem {
    open spec fn begins(t: STok) -> bool {
        ColCon::begins(t) || t == Tok::<Name>::K(K::Check) || t == Tok::<Name>::K(K::References)
    }

    proof fn cat_laws(v: SColItem, t: STok) {
    }

    fn begins_exec(t: &Token) -> (r: bool) {
        match t {
            Tok::K(K::Not) | Tok::K(K::Primary) | Tok::K(K::Unique) | Tok::K(K::Check) | Tok::K(K::References) => true,
            _ => false,
        }
    }
}

pub open spec fn tok_ty(t: STok) -> Option<Ty> {
    match t {
        Tok::K(K::Boolean) => Some(Ty::Bool),
        Tok::K(K::Integer) => Some(Ty::Int),
        Tok::K(K::Text) => Some(Ty::Text),
        _ => None,
    }
}

pub open spec fn p_lit(s: Seq<STok>) -> Option<(Lit<Name>, int)> {
    if s.len() == 0 {
        None
    } else {
        match s[0] {
            Tok::K(K::Null) => Some((Lit::Null, 1)),
            Tok::K(K::True) => Some((Lit::Bool(true), 1)),
            Tok::K(K::False) => Some((Lit::Bool(false), 1)),
            Tok::Num(n) => Some((Lit::Num(n), 1)),
            Tok::Str(b) => Some((Lit::Str(b), 1)),
            Tok::K(K::Minus) => if s.len() > 1 && s[1] is Num {
                Some((Lit::Neg(s[1]->Num_0), 2))
            } else {
                None
            },
            _ => None,
        }
    }
}

pub open spec fn p_def(s: Seq<STok>) -> Option<(SDef, Seq<STok>)> {
    match p_lit(s) {
        None => None,
        Some((lit, n)) => match p_cat::<ColItem>(Seq::empty(), s.skip(n)) {
            Some((cons, r)) => Some((SDef { lit, cons }, r)),
            None => None,
        },
    }
}

proof fn lemma_lit_complete(l: Lit<Name>, r: Seq<STok>)
    ensures
        p_lit(y_lit(l) + r) == Some((l, y_lit(l).len() as int)),
        (y_lit(l) + r).skip(y_lit(l).len() as int) == r,
{
    let s = y_lit(l) + r;
    assert(s[0] == y_lit(l)[0]);
    if l is Neg {
        assert(s[1] == y_lit(l)[1]);
    }
    assert(s.skip(y_lit(l).len() as int) =~= r);
}

impl Syn for Def {
    type V = SDef;

    open spec fn vw(self) -> SDef {
        self@
    }

    open spec fn y(v: SDef) -> Seq<STok> {
        y_def(v)
    }

    open spec fn wf(v: SDef) -> bool {
        wf_def(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(SDef, Seq<STok>)> {
        p_def(s)
    }

    open spec fn ext(t: STok) -> bool {
        ColItem::begins(t) || ColItem::ext(t)
    }

    proof fn sound(s: Seq<STok>) {
        if let Some((v, r)) = p_def(s) {
            let f = |x: SColItem| y_colitem(x);
            let n = (p_lit(s)->0).1;
            lemma_cat_sound::<ColItem>(Seq::empty(), s.skip(n), f);
            assert(y_cat(Seq::<SColItem>::empty(), f) + s.skip(n) =~= s.skip(n));
            assert(s =~= y_lit(v.lit) + s.skip(n));
            assert forall|i: int| 0 <= i < v.cons.len() implies wf_colitem(#[trigger] v.cons[i]) by {
                assert(ColItem::wf(v.cons[i]));
            }
            lemma_assoc(y_lit(v.lit), y_cat(v.cons, f), r);
        }
    }

    proof fn complete(v: SDef, r: Seq<STok>) {
        hide(p_lit);
        hide(y_lit);
        hide(p_cat);
        hide(y_cat);
        let f = |x: SColItem| y_colitem(x);
        lemma_assoc(y_lit(v.lit), y_cat(v.cons, f), r);
        lemma_lit_complete(v.lit, y_cat(v.cons, f) + r);
        assert(all_wf::<ColItem>(v.cons));
        lemma_cat_complete::<ColItem>(Seq::empty(), v.cons, r, f);
        assert(Seq::<SColItem>::empty() + v.cons =~= v.cons);
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        if i >= t.len() {
            return None;
        }
        let ghost s = rest(t@, i as int);
        assert(s[0] == t@[i as int]@);
        assert(s.skip(1) == rest(t@, i + 1));
        let (lit, j) = match &t[i] {
            Tok::K(K::Null) => (Lit::Null, i + 1),
            Tok::K(K::True) => (Lit::Bool(true), i + 1),
            Tok::K(K::False) => (Lit::Bool(false), i + 1),
            Tok::Num(n) => (Lit::Num(*n), i + 1),
            Tok::Str(b) => (Lit::Str(copy_bytes(b.as_slice())), i + 1),
            Tok::K(K::Minus) => {
                if t.len() - i < 2 {
                    return None;
                }
                assert(s[1] == t@[i + 1]@);
                assert(s.skip(2) == rest(t@, i + 2));
                match &t[i + 1] {
                    Tok::Num(n) => (Lit::Neg(*n), i + 2),
                    _ => return None,
                }
            },
            _ => return None,
        };
        match parse_cat::<ColItem>(t, j) {
            Some((c, q)) => {
                assert(vws(c@) =~= items(c@));
                Some((Def { lit, cons: c }, q))
            },
            None => None,
        }
    }
}

pub open spec fn p_coldef(s: Seq<STok>) -> Option<(SColDef, Seq<STok>)> {
    if s.len() >= 2 && s[0] is Id && tok_ty(s[1]) is Some {
        match p_cat::<ColItem>(Seq::empty(), s.skip(2)) {
            Some((c, r)) => match p_opt::<Def>(K::Default, r) {
                Some((d, u)) => Some((SColDef { name: s[0]->Id_0, ty: tok_ty(s[1])->0, cons: c, def: d }, u)),
                None => None,
            },
            None => None,
        }
    } else {
        None
    }
}

impl Syn for ColDef {
    type V = SColDef;

    open spec fn vw(self) -> SColDef {
        self@
    }

    open spec fn y(v: SColDef) -> Seq<STok> {
        y_coldef(v)
    }

    open spec fn wf(v: SColDef) -> bool {
        wf_coldef(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(SColDef, Seq<STok>)> {
        p_coldef(s)
    }

    open spec fn ext(t: STok) -> bool {
        ColItem::begins(t) || ColItem::ext(t) || t == Tok::<Name>::K(K::Default)
    }

    proof fn sound(s: Seq<STok>) {
        if let Some((v, r)) = p_coldef(s) {
            let f = |x: SColItem| y_colitem(x);
            lemma_cat_sound::<ColItem>(Seq::empty(), s.skip(2), f);
            assert(y_cat(Seq::<SColItem>::empty(), f) + s.skip(2) =~= s.skip(2));
            assert(s =~= seq![s[0], s[1]] + s.skip(2));
            let g = |d: SDef| y_def(d);
            let u = (p_cat::<ColItem>(Seq::empty(), s.skip(2))->0).1;
            lemma_opt_sound::<Def>(K::Default, u, g);
            assert forall|i: int| 0 <= i < v.cons.len() implies wf_colitem(#[trigger] v.cons[i]) by {
                assert(ColItem::wf(v.cons[i]));
            }
            let e = y_opt(k(K::Default), v.def, g);
            lemma_assoc(y_cat(v.cons, f), e, r);
            lemma_assoc(seq![s[0], s[1]], y_cat(v.cons, f) + e, r);
        }
    }

    proof fn complete(v: SColDef, r: Seq<STok>) {
        let f = |x: SColItem| y_colitem(x);
        let s = y_coldef(v) + r;
        let g = |d: SDef| y_def(d);
        let e = y_opt(k(K::Default), v.def, g);
        lemma_assoc(y_cat(v.cons, f), e, r);
        assert(s.skip(2) =~= y_cat(v.cons, f) + (e + r));
        if v.def is None {
            assert(e + r =~= r);
        }
        assert(all_wf::<ColItem>(v.cons));
        lemma_cat_complete::<ColItem>(Seq::empty(), v.cons, e + r, f);
        lemma_opt_complete::<Def>(K::Default, v.def, r, g);
        assert(Seq::<SColItem>::empty() + v.cons =~= v.cons);
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        if t.len() - i < 2 {
            return None;
        }
        let ghost s = rest(t@, i as int);
        assert(s[0] == t@[i as int]@);
        assert(s[1] == t@[i + 1]@);
        let ty = match &t[i + 1] {
            Tok::K(K::Boolean) => Ty::Bool,
            Tok::K(K::Integer) => Ty::Int,
            Tok::K(K::Text) => Ty::Text,
            _ => return None,
        };
        if let Tok::Id(n) = &t[i] {
            assert(s.skip(2) == rest(t@, i + 2));
            if let Some((c, j)) = parse_cat::<ColItem>(t, i + 2) {
                assert(vws(c@) =~= items(c@));
                if let Some((d, q)) = parse_opt::<Def>(K::Default, t, j) {
                    return Some((ColDef { name: copy_bytes(n.as_slice()), ty, cons: c, def: d }, q));
                }
            }
        }
        None
    }
}

impl ListSyn for ColDef {
    proof fn list_laws(v: SColDef) {
    }
}

pub open spec fn p_item(s: Seq<STok>) -> Option<(SItem, Seq<STok>)> {
    match PExpr::p(s) {
        Some((e, r)) => match p_opt::<Vec<u8>>(K::As, r) {
            Some((a, u)) => Some((SItem { e, alias: a }, u)),
            None => None,
        },
        None => None,
    }
}

impl Syn for Item {
    type V = SItem;

    open spec fn vw(self) -> SItem {
        self@
    }

    open spec fn y(v: SItem) -> Seq<STok> {
        y_item(v)
    }

    open spec fn wf(v: SItem) -> bool {
        wf_item(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(SItem, Seq<STok>)> {
        p_item(s)
    }

    open spec fn ext(t: STok) -> bool {
        ext_expr(t) || t == Tok::<Name>::K(K::As)
    }

    proof fn sound(s: Seq<STok>) {
        PExpr::sound(s);
        if let Some((e, r)) = PExpr::p(s) {
            let f = |n: Name| y_name(n);
            lemma_opt_sound::<Vec<u8>>(K::As, r, f);
            if let Some((a, u)) = p_opt::<Vec<u8>>(K::As, r) {
                lemma_assoc(y_expr(e), y_opt(k(K::As), a, f), u);
            }
        }
    }

    proof fn complete(v: SItem, r: Seq<STok>) {
        let f = |n: Name| y_name(n);
        let u = y_opt(k(K::As), v.alias, f) + r;
        lemma_opt_complete::<Vec<u8>>(K::As, v.alias, r, f);
        lemma_assoc(y_expr(v.e), y_opt(k(K::As), v.alias, f), r);
        if v.alias is None {
            assert(u =~= r);
        }
        PExpr::complete(v.e, u);
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        let (e, j) = match PExpr::parse(t, i) {
            Some(x) => x,
            None => return None,
        };
        match parse_opt::<Vec<u8>>(K::As, t, j) {
            Some((a, q)) => Some((Item { e, alias: a }, q)),
            None => None,
        }
    }
}

impl ListSyn for Item {
    proof fn list_laws(v: SItem) {
        PExpr::list_laws(v.e);
    }
}

pub open spec fn p_tref(s: Seq<STok>) -> Option<(STableRef, Seq<STok>)> {
    match p_name(s) {
        Some((n, r)) => if starts(r, K::As) {
            match p_name(r.skip(1)) {
                Some((a, u)) => Some((STableRef { table: n, alias: Some(a), with_as: true }, u)),
                None => None,
            }
        } else {
            match p_name(r) {
                Some((a, u)) => Some((STableRef { table: n, alias: Some(a), with_as: false }, u)),
                None => Some((STableRef { table: n, alias: None, with_as: false }, r)),
            }
        },
        None => None,
    }
}

pub open spec fn ext_tref(t: STok) -> bool {
    t is Id || t == Tok::<Name>::K(K::As)
}

impl Syn for TableRef {
    type V = STableRef;

    open spec fn vw(self) -> STableRef {
        self@
    }

    open spec fn y(v: STableRef) -> Seq<STok> {
        y_tref(v)
    }

    open spec fn wf(v: STableRef) -> bool {
        wf_tref(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(STableRef, Seq<STok>)> {
        p_tref(s)
    }

    open spec fn ext(t: STok) -> bool {
        ext_tref(t)
    }

    proof fn sound(s: Seq<STok>) {
        if let Some((v, u)) = p_tref(s) {
            assert(s.skip(1).len() > 0 ==> s.skip(1)[0] == s[1]);
            if v.with_as {
                assert(s.skip(1).skip(1)[0] == s[2]);
            }
            assert(s =~= y_tref(v) + u);
        }
    }

    proof fn complete(v: STableRef, r: Seq<STok>) {
        let s = y_tref(v) + r;
        if v.with_as {
            assert(s.skip(1)[0] == s[1]);
            assert(s.skip(1).skip(1)[0] == s[2]);
            assert(s.skip(1).skip(1).skip(1) =~= r);
        } else if v.alias is Some {
            assert(s.skip(1)[0] == s[1]);
            assert(s.skip(1).skip(1) =~= r);
        } else {
            assert(s.skip(1) =~= r);
        }
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        let (n, j) = match <Vec<u8> as Syn>::parse(t, i) {
            Some(x) => x,
            None => return None,
        };
        if at(t, j, K::As) {
            match <Vec<u8> as Syn>::parse(t, j + 1) {
                Some((a, q)) => Some((TableRef { table: n, alias: Some(a), with_as: true }, q)),
                None => None,
            }
        } else {
            match <Vec<u8> as Syn>::parse(t, j) {
                Some((a, q)) => Some((TableRef { table: n, alias: Some(a), with_as: false }, q)),
                None => Some((TableRef { table: n, alias: None, with_as: false }, j)),
            }
        }
    }
}

proof fn lemma_after(x: K, r: Seq<STok>)
    ensures
        starts(k(x) + r, x),
        (k(x) + r).skip(1) == r,
{
    assert((k(x) + r).skip(1) =~= r);
}

/// How a join begins, and how many tokens that takes.
pub open spec fn p_kind(s: Seq<STok>) -> Option<(JoinKind, int)> {
    if starts(s, K::Comma) {
        Some((JoinKind::Comma, 1))
    } else if starts(s, K::Join) {
        Some((JoinKind::Plain, 1))
    } else if starts(s, K::Cross) && starts(s.skip(1), K::Join) {
        Some((JoinKind::Cross, 2))
    } else if starts(s, K::Inner) && starts(s.skip(1), K::Join) {
        Some((JoinKind::Inner, 2))
    } else if starts(s, K::Left) && starts(s.skip(1), K::Join) {
        Some((JoinKind::Left, 2))
    } else if starts(s, K::Left) && starts(s.skip(1), K::Outer) && starts(s.skip(2), K::Join) {
        Some((JoinKind::LeftOuter, 3))
    } else if starts(s, K::Right) && starts(s.skip(1), K::Join) {
        Some((JoinKind::Right, 2))
    } else if starts(s, K::Right) && starts(s.skip(1), K::Outer) && starts(s.skip(2), K::Join) {
        Some((JoinKind::RightOuter, 3))
    } else if starts(s, K::Full) && starts(s.skip(1), K::Join) {
        Some((JoinKind::Full, 2))
    } else if starts(s, K::Full) && starts(s.skip(1), K::Outer) && starts(s.skip(2), K::Join) {
        Some((JoinKind::FullOuter, 3))
    } else {
        None
    }
}

proof fn lemma_kind_sound(s: Seq<STok>)
    ensures
        p_kind(s) matches Some((j, n)) ==> 0 < n <= s.len() && s == y_kind(j) + s.skip(n),
{
    if let Some((j, n)) = p_kind(s) {
        assert(s[0] == s.skip(0)[0]);
        if n >= 2 {
            assert(s.skip(1)[0] == s[1]);
        }
        if n == 3 {
            assert(s.skip(2)[0] == s[2]);
        }
        assert(s =~= y_kind(j) + s.skip(n));
    }
}

proof fn lemma_kind_complete(j: JoinKind, r: Seq<STok>)
    ensures
        p_kind(y_kind(j) + r) == Some((j, y_kind(j).len() as int)),
        (y_kind(j) + r).skip(y_kind(j).len() as int) == r,
{
    let s = y_kind(j) + r;
    let n = y_kind(j).len() as int;
    assert(s.skip(n) =~= r);
    assert(s[0] == y_kind(j)[0]);
    if n >= 2 {
        assert(s.skip(1)[0] == y_kind(j)[1]);
    }
    if n == 3 {
        assert(s.skip(2)[0] == y_kind(j)[2]);
    }
}

fn parse_kind(t: &Vec<Token>, i: usize) -> (r: Option<(JoinKind, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((k, j)) => i <= j <= t@.len() && p_kind(rest(t@, i as int)) == Some((k, j - i)),
            None => p_kind(rest(t@, i as int)) is None,
        },
{
    if at(t, i, K::Comma) {
        Some((JoinKind::Comma, i + 1))
    } else if at(t, i, K::Join) {
        Some((JoinKind::Plain, i + 1))
    } else if at(t, i, K::Cross) && at(t, i + 1, K::Join) {
        Some((JoinKind::Cross, i + 2))
    } else if at(t, i, K::Inner) && at(t, i + 1, K::Join) {
        Some((JoinKind::Inner, i + 2))
    } else if at(t, i, K::Left) && at(t, i + 1, K::Join) {
        Some((JoinKind::Left, i + 2))
    } else if at(t, i, K::Left) && at(t, i + 1, K::Outer) && at(t, i + 2, K::Join) {
        Some((JoinKind::LeftOuter, i + 3))
    } else if at(t, i, K::Right) && at(t, i + 1, K::Join) {
        Some((JoinKind::Right, i + 2))
    } else if at(t, i, K::Right) && at(t, i + 1, K::Outer) && at(t, i + 2, K::Join) {
        Some((JoinKind::RightOuter, i + 3))
    } else if at(t, i, K::Full) && at(t, i + 1, K::Join) {
        Some((JoinKind::Full, i + 2))
    } else if at(t, i, K::Full) && at(t, i + 1, K::Outer) && at(t, i + 2, K::Join) {
        Some((JoinKind::FullOuter, i + 3))
    } else {
        None
    }
}

/// The table and its ON, after `kind`.
pub open spec fn p_joined(kind: JoinKind, s: Seq<STok>) -> Option<(SJoinItem, Seq<STok>)> {
    match p_tref(s) {
        None => None,
        Some((t, r)) => if !has_on(kind) {
            Some((SJoinItem { kind, t, on: None }, r))
        } else if starts(r, K::On) {
            match PExpr::p(r.skip(1)) {
                Some((e, u)) => Some((SJoinItem { kind, t, on: Some(e) }, u)),
                None => None,
            }
        } else {
            None
        },
    }
}

pub open spec fn p_join(s: Seq<STok>) -> Option<(SJoinItem, Seq<STok>)> {
    match p_kind(s) {
        None => None,
        Some((kind, n)) => p_joined(kind, s.skip(n)),
    }
}

impl Syn for JoinItem {
    type V = SJoinItem;

    open spec fn vw(self) -> SJoinItem {
        self@
    }

    open spec fn y(v: SJoinItem) -> Seq<STok> {
        y_join(v)
    }

    open spec fn wf(v: SJoinItem) -> bool {
        wf_join(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(SJoinItem, Seq<STok>)> {
        p_join(s)
    }

    open spec fn ext(t: STok) -> bool {
        ext_tref(t) || ext_expr(t)
    }

    proof fn sound(s: Seq<STok>) {
        if let Some((v, u)) = p_join(s) {
            lemma_kind_sound(s);
            let w = s.skip((p_kind(s)->0).1);
            TableRef::sound(w);
            let (t, r) = p_tref(w)->0;
            match v.on {
                Some(e) => {
                    lemma_uncons(r);
                    PExpr::sound(r.skip(1));
                    lemma_assoc(k(K::On), y_expr(e), u);
                    lemma_assoc(y_tref(t), k(K::On) + y_expr(e), u);
                    lemma_assoc(y_kind(v.kind), y_tref(t) + (k(K::On) + y_expr(e)), u);
                },
                None => {
                    assert(y_tref(t) + Seq::<STok>::empty() =~= y_tref(t));
                    lemma_assoc(y_kind(v.kind), y_tref(t), u);
                },
            }
        }
    }

    proof fn complete(v: SJoinItem, r: Seq<STok>) {
        hide(p_tref);
        hide(p_kind);
        match v.on {
            Some(e) => {
                let u = k(K::On) + (y_expr(e) + r);
                let w = k(K::On) + y_expr(e);
                lemma_assoc(k(K::On), y_expr(e), r);
                lemma_assoc(y_tref(v.t), w, r);
                lemma_assoc(y_kind(v.kind), y_tref(v.t) + w, r);
                lemma_kind_complete(v.kind, y_tref(v.t) + u);
                lemma_after(K::On, y_expr(e) + r);
                TableRef::complete(v.t, u);
                PExpr::complete(e, r);
            },
            None => {
                assert(y_tref(v.t) + Seq::<STok>::empty() =~= y_tref(v.t));
                lemma_assoc(y_kind(v.kind), y_tref(v.t), r);
                lemma_kind_complete(v.kind, y_tref(v.t) + r);
                TableRef::complete(v.t, r);
            },
        }
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        let (kind, i) = match parse_kind(t, i) {
            Some(x) => x,
            None => return None,
        };
        let (x, j) = match TableRef::parse(t, i) {
            Some(x) => x,
            None => return None,
        };
        if matches!(kind, JoinKind::Comma | JoinKind::Cross) {
            Some((JoinItem { kind, t: x, on: None }, j))
        } else if at(t, j, K::On) {
            match PExpr::parse(t, j + 1) {
                Some((e, q)) => Some((JoinItem { kind, t: x, on: Some(e) }, q)),
                None => None,
            }
        } else {
            None
        }
    }
}

impl CatSyn for JoinItem {
    open spec fn begins(t: STok) -> bool {
        cl(t) == 2
    }

    proof fn cat_laws(v: SJoinItem, t: STok) {
    }

    fn begins_exec(t: &Token) -> (r: bool) {
        match t {
            Tok::K(K::Comma) | Tok::K(K::Join) | Tok::K(K::Cross) | Tok::K(K::Inner) | Tok::K(K::Left) | Tok::K(K::Right) | Tok::K(K::Full) => true,
            _ => false,
        }
    }
}

pub open spec fn p_order(s: Seq<STok>) -> Option<(SOrderItem, Seq<STok>)> {
    match PExpr::p(s) {
        Some((e, r)) => if starts(r, K::Desc) {
            Some((SOrderItem { e, dir: Some(true) }, r.skip(1)))
        } else if starts(r, K::Asc) {
            Some((SOrderItem { e, dir: Some(false) }, r.skip(1)))
        } else {
            Some((SOrderItem { e, dir: None }, r))
        },
        None => None,
    }
}

impl Syn for OrderItem {
    type V = SOrderItem;

    open spec fn vw(self) -> SOrderItem {
        self@
    }

    open spec fn y(v: SOrderItem) -> Seq<STok> {
        y_order(v)
    }

    open spec fn wf(v: SOrderItem) -> bool {
        wf_order(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(SOrderItem, Seq<STok>)> {
        p_order(s)
    }

    open spec fn ext(t: STok) -> bool {
        ext_expr(t) || t == Tok::<Name>::K(K::Asc) || t == Tok::<Name>::K(K::Desc)
    }

    proof fn sound(s: Seq<STok>) {
        PExpr::sound(s);
        if let Some((e, r)) = PExpr::p(s) {
            let (v, u) = p_order(s)->0;
            if v.dir is Some {
                lemma_uncons(r);
            }
            assert(s =~= y_order(v) + u);
        }
    }

    proof fn complete(v: SOrderItem, r: Seq<STok>) {
        let d = match v.dir {
            Some(true) => k(K::Desc),
            Some(false) => k(K::Asc),
            None => Seq::empty(),
        };
        let u = d + r;
        assert(y_order(v) + r =~= y_expr(v.e) + u);
        if v.dir is Some {
            assert(u.skip(1) =~= r);
        } else {
            assert(u =~= r);
        }
        PExpr::complete(v.e, u);
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        match PExpr::parse(t, i) {
            Some((e, j)) => if at(t, j, K::Desc) {
                Some((OrderItem { e, dir: Some(true) }, j + 1))
            } else if at(t, j, K::Asc) {
                Some((OrderItem { e, dir: Some(false) }, j + 1))
            } else {
                Some((OrderItem { e, dir: None }, j))
            },
            None => None,
        }
    }
}

impl ListSyn for OrderItem {
    proof fn list_laws(v: SOrderItem) {
        PExpr::list_laws(v.e);
    }
}

pub open spec fn p_set(s: Seq<STok>) -> Option<(SSetItem, Seq<STok>)> {
    match p_name(s) {
        Some((n, r)) => if starts(r, K::Eq) {
            match PExpr::p(r.skip(1)) {
                Some((e, u)) => Some((SSetItem { name: n, e }, u)),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

impl Syn for SetItem {
    type V = SSetItem;

    open spec fn vw(self) -> SSetItem {
        self@
    }

    open spec fn y(v: SSetItem) -> Seq<STok> {
        y_set(v)
    }

    open spec fn wf(v: SSetItem) -> bool {
        wf_set(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(SSetItem, Seq<STok>)> {
        p_set(s)
    }

    open spec fn ext(t: STok) -> bool {
        ext_expr(t)
    }

    proof fn sound(s: Seq<STok>) {
        if let Some((v, u)) = p_set(s) {
            assert(s.skip(1)[0] == s[1]);
            PExpr::sound(s.skip(1).skip(1));
            assert(s =~= seq![s[0], s[1]] + s.skip(1).skip(1));
            assert(s =~= y_set(v) + u);
        }
    }

    proof fn complete(v: SSetItem, r: Seq<STok>) {
        let s = y_set(v) + r;
        assert(s.skip(1)[0] == s[1]);
        assert(s.skip(1).skip(1) =~= y_expr(v.e) + r);
        PExpr::complete(v.e, r);
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        match <Vec<u8> as Syn>::parse(t, i) {
            Some((n, j)) => if at(t, j, K::Eq) {
                match PExpr::parse(t, j + 1) {
                    Some((e, q)) => Some((SetItem { name: n, e }, q)),
                    None => None,
                }
            } else {
                None
            },
            None => None,
        }
    }
}

impl ListSyn for SetItem {
    proof fn list_laws(v: SSetItem) {
    }
}

pub open spec fn p_num(s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    if s.len() > 0 {
        match s[0] {
            Tok::Num(n) => Some((Expr::Num(n), s.skip(1))),
            Tok::Param(n) => Some((Expr::Param(n), s.skip(1))),
            _ => None,
        }
    } else {
        None
    }
}

proof fn lemma_num_sound(s: Seq<STok>)
    ensures
        p_num(s) matches Some((e, r)) ==> is_num(e) && s == y_expr(e) + r,
{
    if s.len() > 0 {
        lemma_uncons(s);
    }
}

proof fn lemma_num_complete(e: SExpr, r: Seq<STok>)
    requires
        is_num(e),
    ensures
        p_num(y_expr(e) + r) == Some((e, r)),
{
    assert((y_expr(e) + r).skip(1) =~= r);
}

fn parse_num(t: &Vec<Token>, i: usize) -> (r: Option<(PExpr, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_num(rest(t@, i as int)) == Some((ev(v), rest(t@, j as int))),
            None => p_num(rest(t@, i as int)) is None,
        },
{
    if i < t.len() {
        assert(rest(t@, i as int)[0] == t@[i as int]@);
        match &t[i] {
            Tok::Num(n) => return Some((Expr::Num(*n), i + 1)),
            Tok::Param(n) => return Some((Expr::Param(*n), i + 1)),
            _ => {},
        }
    }
    None
}

pub open spec fn p_limit(s: Seq<STok>) -> Option<(SLimitC, Seq<STok>)> {
    match p_num(s) {
        Some((n, r)) => if starts(r, K::Offset) {
            match p_num(r.skip(1)) {
                Some((m, u)) => Some((SLimitC { n, off: Some(m) }, u)),
                None => None,
            }
        } else {
            Some((SLimitC { n, off: None }, r))
        },
        None => None,
    }
}

impl Syn for LimitC {
    type V = SLimitC;

    open spec fn vw(self) -> SLimitC {
        self@
    }

    open spec fn y(v: SLimitC) -> Seq<STok> {
        y_limit(v)
    }

    open spec fn wf(v: SLimitC) -> bool {
        wf_limit(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(SLimitC, Seq<STok>)> {
        p_limit(s)
    }

    open spec fn ext(t: STok) -> bool {
        t == Tok::<Name>::K(K::Offset)
    }

    proof fn sound(s: Seq<STok>) {
        lemma_num_sound(s);
        if let Some((v, u)) = p_limit(s) {
            let (n, r) = p_num(s)->0;
            if v.off is Some {
                lemma_uncons(r);
                lemma_num_sound(r.skip(1));
            }
            assert(s =~= y_limit(v) + u);
        }
    }

    proof fn complete(v: SLimitC, r: Seq<STok>) {
        let u = y_opt(k(K::Offset), v.off, |e: SExpr| y_expr(e)) + r;
        assert(y_limit(v) + r =~= y_expr(v.n) + u);
        lemma_num_complete(v.n, u);
        match v.off {
            Some(m) => {
                assert(u.skip(1) =~= y_expr(m) + r);
                lemma_num_complete(m, r);
            },
            None => {
                assert(u =~= r);
            },
        }
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        match parse_num(t, i) {
            Some((n, j)) => if at(t, j, K::Offset) {
                match parse_num(t, j + 1) {
                    Some((m, q)) => Some((LimitC { n, off: Some(m) }, q)),
                    None => None,
                }
            } else {
                Some((LimitC { n, off: None }, j))
            },
            None => None,
        }
    }
}

// ---- ( list ) ----

pub open spec fn p_paren<T: Syn>(s: Seq<STok>) -> Option<(Seq<T::V>, Seq<STok>)> {
    if starts(s, K::LParen) {
        match p_list::<T>(Seq::empty(), s.skip(1)) {
            Some((v, r)) => if starts(r, K::RParen) {
                Some((v, r.skip(1)))
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

#[verifier::spinoff_prover]
proof fn lemma_paren_sound<T: ListSyn>(s: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
    ensures
        p_paren::<T>(s) matches Some((v, r)) ==> all_wf::<T>(v) && v.len() > 0 && s == k(K::LParen) + y_list(v, f) + k(K::RParen)
            + r,
{
    if starts(s, K::LParen) {
        lemma_list0_sound::<T>(s.skip(1), f);
        if let Some((v, r)) = p_list::<T>(Seq::empty(), s.skip(1)) {
            if starts(r, K::RParen) {
                lemma_uncons(s);
                lemma_uncons(r);
                assert(s =~= k(K::LParen) + y_list(v, f) + k(K::RParen) + r.skip(1));
            }
        }
    }
}

proof fn lemma_paren_complete<T: ListSyn>(v: Seq<T::V>, r: Seq<STok>, f: spec_fn(T::V) -> Seq<STok>)
    requires
        is_y::<T>(f),
        all_wf::<T>(v),
        v.len() > 0,
        !T::ext(Tok::K(K::RParen)),
    ensures
        p_paren::<T>(k(K::LParen) + y_list(v, f) + k(K::RParen) + r) == Some((v, r)),
{
    let u = k(K::RParen) + r;
    let s = k(K::LParen) + y_list(v, f) + k(K::RParen) + r;
    assert(s.skip(1) =~= y_list(v, f) + u);
    lemma_list0_complete::<T>(v, u, f);
    assert(u.skip(1) =~= r);
}

fn parse_paren<T: ListSyn>(t: &Vec<Token>, i: usize) -> (r: Option<(Vec<T>, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_paren::<T>(rest(t@, i as int)) == Some((vws(v@), rest(t@, j as int))),
            None => p_paren::<T>(rest(t@, i as int)) is None,
        },
{
    if !at(t, i, K::LParen) {
        return None;
    }
    match parse_list::<T>(t, i + 1) {
        Some((v, j)) => if at(t, j, K::RParen) {
            Some((v, j + 1))
        } else {
            None
        },
        None => None,
    }
}

impl Syn for Vec<Expr<Vec<u8>>> {
    type V = Seq<SExpr>;

    open spec fn vw(self) -> Seq<SExpr> {
        exprs(self@)
    }

    open spec fn y(v: Seq<SExpr>) -> Seq<STok> {
        y_tuple(v)
    }

    open spec fn wf(v: Seq<SExpr>) -> bool {
        wf_tuple(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(Seq<SExpr>, Seq<STok>)> {
        p_paren::<PExpr>(s)
    }

    open spec fn ext(t: STok) -> bool {
        false
    }

    proof fn sound(s: Seq<STok>) {
        lemma_paren_sound::<PExpr>(s, |e: SExpr| y_expr(e));
        if let Some((v, r)) = p_paren::<PExpr>(s) {
            assert forall|i: int| 0 <= i < v.len() implies wf_expr(#[trigger] v[i]) by {
                assert(PExpr::wf(v[i]));
            }
        }
    }

    proof fn complete(v: Seq<SExpr>, r: Seq<STok>) {
        lemma_paren_complete::<PExpr>(v, r, |e: SExpr| y_expr(e));
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        match parse_paren::<PExpr>(t, i) {
            Some((v, j)) => {
                assert(vws(v@) =~= exprs(v@));
                Some((v, j))
            },
            None => None,
        }
    }
}

impl ListSyn for Vec<Expr<Vec<u8>>> {
    proof fn list_laws(v: Seq<SExpr>) {
    }
}

// ---- constraints of a table ----

/// After the comma: how many words there are before the names, and which constraint it is.
pub open spec fn p_tabcon(s: Seq<STok>) -> Option<(STabCon, Seq<STok>)> {
    if starts(s, K::Comma) && starts(s.skip(1), K::Primary) && starts(s.skip(2), K::Key) {
        match p_paren::<Vec<u8>>(s.skip(3)) {
            Some((ns, r)) => Some((STabCon::PrimaryKey(ns), r)),
            None => None,
        }
    } else if starts(s, K::Comma) && starts(s.skip(1), K::Unique) {
        match p_paren::<Vec<u8>>(s.skip(2)) {
            Some((ns, r)) => Some((STabCon::Unique(ns), r)),
            None => None,
        }
    } else if starts(s, K::Comma) && starts(s.skip(1), K::Check) {
        match p_check(s.skip(2)) {
            Some((e, r)) => Some((STabCon::Check(e), r)),
            None => None,
        }
    } else if starts(s, K::Comma) && starts(s.skip(1), K::Foreign) && starts(s.skip(2), K::Key) {
        match p_paren::<Vec<u8>>(s.skip(3)) {
            Some((ns, r)) => match p_fk(r) {
                Some((f, u)) => Some((STabCon::Refs(ns, f), u)),
                None => None,
            },
            None => None,
        }
    } else {
        None
    }
}

fn parse_foreign(t: &Vec<Token>, i: usize) -> (r: Option<(TabCon, usize)>)
    requires
        i < t@.len() <= usize::MAX,
        starts(rest(t@, i as int), K::Comma),
        !starts(rest(t@, i as int).skip(1), K::Primary),
        !starts(rest(t@, i as int).skip(1), K::Unique),
        !starts(rest(t@, i as int).skip(1), K::Check),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_tabcon(rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_tabcon(rest(t@, i as int)) is None,
        },
{
    hide(p_paren);
    hide(p_check);
    hide(p_fk);
    broadcast use group_rest;

    assert(rest(t@, i as int).skip(1) == rest(t@, i + 1));
    if !at(t, i + 1, K::Foreign) {
        return None;
    }
    assert(rest(t@, i as int).skip(2) == rest(t@, i + 2));
    if !at(t, i + 2, K::Key) {
        return None;
    }
    assert(rest(t@, i as int).skip(3) == rest(t@, i + 3));
    if let Some((ns, j)) = parse_paren::<Vec<u8>>(t, i + 3) {
        assert(vws(ns@) =~= names(ns@));
        if let Some((f, q)) = Fk::parse(t, j) {
            return Some((TabCon::Refs(ns, f), q));
        }
    }
    None
}

proof fn lemma_tabcon_check(e: SExpr, r: Seq<STok>)
    requires
        wf_expr(e),
    ensures
        p_tabcon(y_tabcon(STabCon::Check(e)) + r) == Some((STabCon::Check(e), r)),
{
    hide(p_paren);
    hide(p_check);
    hide(p_fk);
    let s = y_tabcon(STabCon::Check(e)) + r;
    assert(s.skip(1)[0] == s[1]);
    assert(s.skip(2) =~= y_tuple(seq![e]) + r);
    lemma_check_complete(e, r);
}

proof fn lemma_tabcon_refs(ns: Seq<Name>, f: SFk, r: Seq<STok>)
    requires
        ns.len() > 0,
        Fk::wf(f),
        r.len() > 0 ==> !Fk::ext(r[0]),
    ensures
        p_tabcon(y_tabcon(STabCon::Refs(ns, f)) + r) == Some((STabCon::Refs(ns, f), r)),
{
    hide(p_paren);
    hide(p_check);
    hide(p_fk);
    hide(y_fk);
    let s = y_tabcon(STabCon::Refs(ns, f)) + r;
    assert(s.skip(1)[0] == s[1]);
    assert(s.skip(2)[0] == s[2]);
    assert(s.skip(3) =~= y_names(ns) + (y_fk(f) + r));
    lemma_paren_complete::<Vec<u8>>(ns, y_fk(f) + r, |n: Name| y_name(n));
    Fk::complete(f, r);
}

proof fn lemma_tabcon_names(ns: Seq<Name>, uniq: bool, r: Seq<STok>)
    requires
        ns.len() > 0,
    ensures
        ({
            let v = if uniq { STabCon::Unique(ns) } else { STabCon::PrimaryKey(ns) };
            p_tabcon(y_tabcon(v) + r) == Some((v, r))
        }),
{
    hide(p_paren);
    hide(p_check);
    hide(p_fk);
    let s = y_tabcon(if uniq { STabCon::Unique(ns) } else { STabCon::PrimaryKey(ns) }) + r;
    assert(s.skip(1)[0] == s[1]);
    if uniq {
        assert(s.skip(2) =~= y_names(ns) + r);
    } else {
        assert(s.skip(2)[0] == s[2]);
        assert(s.skip(3) =~= y_names(ns) + r);
    }
    lemma_paren_complete::<Vec<u8>>(ns, r, |n: Name| y_name(n));
}

impl Syn for TabCon {
    type V = STabCon;

    open spec fn vw(self) -> STabCon {
        self@
    }

    open spec fn y(v: STabCon) -> Seq<STok> {
        y_tabcon(v)
    }

    open spec fn wf(v: STabCon) -> bool {
        wf_tabcon(v)
    }

    open spec fn p(s: Seq<STok>) -> Option<(STabCon, Seq<STok>)> {
        p_tabcon(s)
    }

    open spec fn ext(t: STok) -> bool {
        t == Tok::<Name>::K(K::LParen) || t == Tok::<Name>::K(K::On)
    }

    proof fn sound(s: Seq<STok>) {
        hide(p_paren);
        hide(p_check);
        hide(p_fk);
        hide(y_fk);
        if let Some((v, r)) = p_tabcon(s) {
            assert(s.skip(1)[0] == s[1]);
            if let STabCon::Check(e) = v {
                lemma_check_sound(s.skip(2));
                let g = seq![s[0], s[1]];
                assert(s =~= g + s.skip(2));
                lemma_assoc(g, y_tuple(seq![e]), r);
                return ;
            }
            let (n, ns) = match v {
                STabCon::PrimaryKey(ns) => (3int, ns),
                STabCon::Unique(ns) => (2int, ns),
                STabCon::Refs(ns, _) => (3int, ns),
                STabCon::Check(_) => (2int, Seq::empty()),
            };
            if n == 3 {
                assert(s.skip(2)[0] == s[2]);
            }
            lemma_paren_sound::<Vec<u8>>(s.skip(n), |n: Name| y_name(n));
            if let STabCon::Refs(_, f) = v {
                let u = (p_paren::<Vec<u8>>(s.skip(3))->0).1;
                Fk::sound(u);
                let g = seq![s[0], s[1], s[2]];
                assert(s =~= g + s.skip(3));
                lemma_assoc(y_names(ns), y_fk(f), r);
                lemma_assoc(g, y_names(ns) + y_fk(f), r);
                return ;
            }
            let g = y_tabcon(v).take(n);
            assert(g + y_names(ns) =~= y_tabcon(v));
            assert(s =~= g + s.skip(n));
            lemma_assoc(g, y_names(ns), r);
        }
    }

    proof fn complete(v: STabCon, r: Seq<STok>) {
        hide(p_tabcon);
        hide(y_tabcon);
        match v {
            STabCon::Check(e) => lemma_tabcon_check(e, r),
            STabCon::Refs(ns, f) => lemma_tabcon_refs(ns, f, r),
            STabCon::PrimaryKey(ns) => lemma_tabcon_names(ns, false, r),
            STabCon::Unique(ns) => lemma_tabcon_names(ns, true, r),
        }
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        hide(p_paren);
        hide(p_check);
        hide(p_fk);
        if !at(t, i, K::Comma) {
            return None;
        }
        let u = if at(t, i + 1, K::Primary) {
            if !at(t, i + 2, K::Key) {
                return None;
            }
            false
        } else if at(t, i + 1, K::Unique) {
            true
        } else if at(t, i + 1, K::Check) {
            return match parse_check(t, i + 2) {
                Some((e, j)) => Some((TabCon::Check(e), j)),
                None => None,
            };
        } else {
            return parse_foreign(t, i);
        };
        match parse_paren::<Vec<u8>>(t, if u { i + 2 } else { i + 3 }) {
            Some((ns, j)) => {
                assert(vws(ns@) =~= names(ns@));
                Some((if u { TabCon::Unique(ns) } else { TabCon::PrimaryKey(ns) }, j))
            },
            None => None,
        }
    }
}

impl CatSyn for TabCon {
    open spec fn begins(t: STok) -> bool {
        t == Tok::<Name>::K(K::Comma)
    }

    proof fn cat_laws(v: STabCon, t: STok) {
    }

    fn begins_exec(t: &Token) -> (r: bool) {
        match t {
            Tok::K(K::Comma) => true,
            _ => false,
        }
    }
}

// ---- SELECT ----

/// Position of the clause a token starts, among those that can follow the select list; 0 for any other token.
pub open spec fn cl(t: STok) -> int {
    match t {
        Tok::K(K::From) => 1,
        Tok::K(K::Comma) | Tok::K(K::Join) | Tok::K(K::Cross) | Tok::K(K::Inner) | Tok::K(K::Left) | Tok::K(K::Right) | Tok::K(K::Full) => 2,
        Tok::K(K::Where) => 3,
        Tok::K(K::Group) => 4,
        Tok::K(K::Having) => 5,
        Tok::K(K::Order) => 6,
        Tok::K(K::Limit) => 7,
        // of UNION and ON CONFLICT
        Tok::K(K::Union) => 8,
        Tok::K(K::On) => 9,
        Tok::K(K::Returning) => 10,
        Tok::K(K::Semi) => 11,
        _ => 0,
    }
}

/// `s` is empty or starts with clause `n` or a later one.
pub open spec fn fol(s: Seq<STok>, n: int) -> bool {
    s.len() > 0 ==> cl(s[0]) >= n
}

pub open spec fn p_items(s: Seq<STok>) -> Option<(Seq<SItem>, Seq<STok>)> {
    if starts(s, K::Star) {
        Some((Seq::empty(), s.skip(1)))
    } else {
        p_list::<Item>(Seq::empty(), s)
    }
}

pub open spec fn p_joins(from: bool, s: Seq<STok>) -> Option<(Seq<SJoinItem>, Seq<STok>)> {
    if from {
        p_cat::<JoinItem>(Seq::empty(), s)
    } else {
        Some((Seq::empty(), s))
    }
}

/// From WHERE on, given what comes before.
pub open spec fn p_tail(distinct: bool, items: Seq<SItem>, from: Option<STableRef>, joins: Seq<SJoinItem>, s: Seq<STok>) -> Option<
    (SSelect, Seq<STok>),
> {
    match p_opt::<PExpr>(K::Where, s) {
        None => None,
        Some((wher, s)) => match p_optl::<ColRef>(K::Group, K::By, s) {
            None => None,
            Some((group, s)) => match p_opt::<PExpr>(K::Having, s) {
                None => None,
                Some((having, s)) => match p_optl::<OrderItem>(K::Order, K::By, s) {
                    None => None,
                    Some((order, s)) => match p_opt::<LimitC>(K::Limit, s) {
                        None => None,
                        Some((limit, s)) => Some((SSelect { distinct, items, from, joins, wher, group, having, order, limit }, s)),
                    },
                },
            },
        },
    }
}

pub open spec fn p_select(s: Seq<STok>) -> Option<(SSelect, Seq<STok>)> {
    if !starts(s, K::Select) {
        None
    } else {
        let distinct = starts(s.skip(1), K::Distinct);
        match p_items(s.skip(if distinct { 2 } else { 1 })) {
            None => None,
            Some((items, s)) => match p_opt::<TableRef>(K::From, s) {
                None => None,
                Some((from, s)) => match p_joins(from is Some, s) {
                    None => None,
                    Some((joins, s)) => p_tail(distinct, items, from, joins, s),
                },
            },
        }
    }
}

/// The text of a SELECT from WHERE on.
spec fn y_tail(s: SSelect) -> Seq<STok> {
    y_where(s.wher) + (y_optl(seq![Tok::K(K::Group), Tok::K(K::By)], s.group, |c: SColRef| y_colref(c)) + (y_opt(
        k(K::Having),
        s.having,
        |e: SExpr| y_expr(e),
    ) + (y_optl(seq![Tok::K(K::Order), Tok::K(K::By)], s.order, |o: SOrderItem| y_order(o)) + y_opt(
        k(K::Limit),
        s.limit,
        |l: SLimitC| y_limit(l),
    ))))
}

spec fn wf_tail(s: SSelect) -> bool {
    &&& wf_opt(s.wher)
    &&& wf_opt(s.having)
    &&& forall|i: int| 0 <= i < s.order.len() ==> wf_order(#[trigger] s.order[i])
    &&& s.limit matches Some(l) ==> wf_limit(l)
}

proof fn lemma_tail_sound(distinct: bool, items: Seq<SItem>, from: Option<STableRef>, joins: Seq<SJoinItem>, s: Seq<STok>)
    ensures
        p_tail(distinct, items, from, joins, s) matches Some((q, r)) ==> wf_tail(q) && s == y_tail(q) + r && q.distinct == distinct && q.items == items && q.from
            == from && q.joins == joins,
{
    let fe = |e: SExpr| y_expr(e);
    let fc = |c: SColRef| y_colref(c);
    let fo = |o: SOrderItem| y_order(o);
    let fl = |l: SLimitC| y_limit(l);
    if let Some((q, r)) = p_tail(distinct, items, from, joins, s) {
        lemma_opt_sound::<PExpr>(K::Where, s, fe);
        let s1 = (p_opt::<PExpr>(K::Where, s)->0).1;
        lemma_optl_sound::<ColRef>(K::Group, K::By, s1, fc);
        let s2 = (p_optl::<ColRef>(K::Group, K::By, s1)->0).1;
        lemma_opt_sound::<PExpr>(K::Having, s2, fe);
        let s3 = (p_opt::<PExpr>(K::Having, s2)->0).1;
        lemma_optl_sound::<OrderItem>(K::Order, K::By, s3, fo);
        let s4 = (p_optl::<OrderItem>(K::Order, K::By, s3)->0).1;
        lemma_opt_sound::<LimitC>(K::Limit, s4, fl);
        let a = y_where(q.wher);
        let b = y_optl(seq![Tok::K(K::Group), Tok::K(K::By)], q.group, fc);
        let c = y_opt(k(K::Having), q.having, fe);
        let d = y_optl(seq![Tok::K(K::Order), Tok::K(K::By)], q.order, fo);
        let e = y_opt(k(K::Limit), q.limit, fl);
        lemma_assoc(d, e, r);
        lemma_assoc(c, d + e, r);
        lemma_assoc(b, c + (d + e), r);
        lemma_assoc(a, b + (c + (d + e)), r);
        assert forall|i: int| 0 <= i < q.order.len() implies wf_order(#[trigger] q.order[i]) by {
            assert(OrderItem::wf(q.order[i]));
        }
    }
}

/// The text of a SELECT from WHERE on, clause by clause.
proof fn lemma_tail_parts(q: SSelect, r: Seq<STok>, s1: Seq<STok>, s2: Seq<STok>, s3: Seq<STok>, s4: Seq<STok>)
    requires
        s4 == y_opt(k(K::Limit), q.limit, |l: SLimitC| y_limit(l)) + r,
        s3 == y_optl(seq![Tok::K(K::Order), Tok::K(K::By)], q.order, |o: SOrderItem| y_order(o)) + s4,
        s2 == y_opt(k(K::Having), q.having, |e: SExpr| y_expr(e)) + s3,
        s1 == y_optl(seq![Tok::K(K::Group), Tok::K(K::By)], q.group, |c: SColRef| y_colref(c)) + s2,
        fol(r, 8),
    ensures
        y_tail(q) + r == y_where(q.wher) + s1,
        fol(s4, 7),
        fol(s3, 6),
        fol(s2, 5),
        fol(s1, 4),
        fol(y_tail(q) + r, 3),
{
    hide(p_opt);
    hide(p_optl);
    let fe = |e: SExpr| y_expr(e);
    let fc = |c: SColRef| y_colref(c);
    let fo = |o: SOrderItem| y_order(o);
    let fl = |l: SLimitC| y_limit(l);
    let a = y_where(q.wher);
    let b = y_optl(seq![Tok::K(K::Group), Tok::K(K::By)], q.group, fc);
    let c = y_opt(k(K::Having), q.having, fe);
    let d = y_optl(seq![Tok::K(K::Order), Tok::K(K::By)], q.order, fo);
    let e = y_opt(k(K::Limit), q.limit, fl);
    lemma_assoc(d, e, r);
    lemma_assoc(c, d + e, r);
    lemma_assoc(b, c + (d + e), r);
    lemma_assoc(a, b + (c + (d + e)), r);
    lemma_fol(e, r, 7);
    lemma_fol(d, s4, 6);
    lemma_fol(c, s3, 5);
    lemma_fol(b, s2, 4);
    lemma_fol(a, s1, 3);
}

#[verifier::spinoff_prover]
proof fn lemma_tail_complete(q: SSelect, r: Seq<STok>)
    requires
        wf_tail(q),
        fol(r, 8),
    ensures
        p_tail(q.distinct, q.items, q.from, q.joins, y_tail(q) + r) == Some((q, r)),
        fol(y_tail(q) + r, 3),
{
    hide(p_opt);
    hide(p_optl);
    let fe = |e: SExpr| y_expr(e);
    let fc = |c: SColRef| y_colref(c);
    let fo = |o: SOrderItem| y_order(o);
    let fl = |l: SLimitC| y_limit(l);
    let s4 = y_opt(k(K::Limit), q.limit, fl) + r;
    let s3 = y_optl(seq![Tok::K(K::Order), Tok::K(K::By)], q.order, fo) + s4;
    let s2 = y_opt(k(K::Having), q.having, fe) + s3;
    let s1 = y_optl(seq![Tok::K(K::Group), Tok::K(K::By)], q.group, fc) + s2;
    lemma_tail_parts(q, r, s1, s2, s3, s4);
    lemma_opt_complete::<LimitC>(K::Limit, q.limit, r, fl);
    lemma_optl_complete::<OrderItem>(K::Order, K::By, q.order, s4, fo);
    lemma_opt_complete::<PExpr>(K::Having, q.having, s3, fe);
    lemma_optl_complete::<ColRef>(K::Group, K::By, q.group, s2, fc);
    lemma_opt_complete::<PExpr>(K::Where, q.wher, s1, fe);
}

/// Clause `n` or nothing, followed by later clauses, is followed by clause `n` or a later one.
proof fn lemma_fol(a: Seq<STok>, r: Seq<STok>, n: int)
    requires
        a.len() > 0 ==> cl(a[0]) == n,
        fol(r, n + 1),
    ensures
        fol(a + r, n),
{
    if a.len() == 0 {
        assert(a + r =~= r);
    }
}

proof fn lemma_items_sound(s: Seq<STok>)
    ensures
        p_items(s) matches Some((v, r)) ==> all_wf::<Item>(v) && s == y_items(v) + r,
{
    if starts(s, K::Star) {
        lemma_uncons(s);
    } else {
        lemma_list0_sound::<Item>(s, |i: SItem| y_item(i));
    }
}

proof fn lemma_items_start(v: Seq<SItem>, r: Seq<STok>)
    requires
        all_wf::<Item>(v),
    ensures
        !starts(y_items(v) + r, K::Distinct),
{
    if v.len() > 0 {
        assert(Item::wf(v[0]));
        lemma_star(v[0].e);
        assert((y_items(v) + r)[0] == y_expr(v[0].e)[0]);
    }
}

proof fn lemma_items_complete(v: Seq<SItem>, r: Seq<STok>)
    requires
        all_wf::<Item>(v),
        fol(r, 1),
        !starts(r, K::Comma),
    ensures
        p_items(y_items(v) + r) == Some((v, r)),
{
    if v.len() == 0 {
        lemma_cons_skip(Tok::K(K::Star), r);
        assert(v =~= Seq::empty());
    } else {
        let f = |i: SItem| y_item(i);
        lemma_list0_complete::<Item>(v, r, f);
        assert(Item::wf(v[0]));
        lemma_star(v[0].e);
        assert((y_items(v) + r)[0] == y_expr(v[0].e)[0]);
    }
}

proof fn lemma_select_sound(s: Seq<STok>)
    ensures
        p_select(s) matches Some((q, r)) ==> wf_select(q) && s == y_select(q) + r,
{
    if let Some((q, r)) = p_select(s) {
        let ft = |t: STableRef| y_tref(t);
        let fj = |j: SJoinItem| y_join(j);
        lemma_uncons(s);
        let v = y_distinct(q.distinct);
        let s0 = s.skip(if q.distinct { 2 } else { 1 });
        assert(s.skip(1) =~= v + s0);
        lemma_items_sound(s0);
        let s1 = (p_items(s0)->0).1;
        lemma_opt_sound::<TableRef>(K::From, s1, ft);
        let (from, s2) = p_opt::<TableRef>(K::From, s1)->0;
        lemma_cat_sound::<JoinItem>(Seq::empty(), s2, fj);
        assert(y_cat(Seq::<SJoinItem>::empty(), fj) + s2 =~= s2);
        let s3 = (p_joins(from is Some, s2)->0).1;
        lemma_tail_sound(q.distinct, q.items, q.from, q.joins, s3);
        let a = y_items(q.items);
        let b = y_opt(k(K::From), q.from, ft);
        let c = y_cat(q.joins, fj);
        let d = y_tail(q);
        lemma_assoc(c, d, r);
        lemma_assoc(b, c + d, r);
        lemma_assoc(a, b + (c + d), r);
        lemma_assoc(v, a + (b + (c + d)), r);
        lemma_assoc(k(K::Select), v + (a + (b + (c + d))), r);
        assert forall|i: int| 0 <= i < q.items.len() implies wf_item(#[trigger] q.items[i]) by {
            assert(Item::wf(q.items[i]));
        }
        assert forall|i: int| 0 <= i < q.joins.len() implies wf_join(#[trigger] q.joins[i]) by {
            assert(JoinItem::wf(q.joins[i]));
        }
    }
}

/// SELECT, DISTINCT or not, and the select list.
proof fn lemma_select_head(d: bool, v: Seq<SItem>, r: Seq<STok>)
    requires
        all_wf::<Item>(v),
    ensures
        ({
            let s = k(K::Select) + (y_distinct(d) + (y_items(v) + r));
            &&& starts(s, K::Select)
            &&& starts(s.skip(1), K::Distinct) == d
            &&& s.skip(if d { 2 } else { 1 }) == y_items(v) + r
        }),
{
    let t = y_items(v) + r;
    lemma_cons_skip(Tok::K(K::Select), y_distinct(d) + t);
    if d {
        lemma_cons_skip(Tok::K(K::Distinct), t);
        assert((k(K::Select) + (y_distinct(d) + t)).skip(2) =~= t);
    } else {
        assert(y_distinct(d) + t =~= t);
        lemma_items_start(v, r);
    }
}

proof fn lemma_joins_fol(js: Seq<SJoinItem>, r: Seq<STok>)
    requires
        all_wf::<JoinItem>(js),
        fol(r, 3),
    ensures
        fol(y_cat(js, |j: SJoinItem| y_join(j)) + r, 2),
{
    let c = y_cat(js, |j: SJoinItem| y_join(j));
    if js.len() > 0 {
        assert(JoinItem::wf(js[0]));
        assert(c[0] == y_join(js[0])[0]);
        assert(y_join(js[0])[0] == y_kind(js[0].kind)[0]);
        assert(cl(c[0]) == 2);
    }
    lemma_fol(c, r, 2);
}

#[verifier::spinoff_prover]
proof fn lemma_select_complete(q: SSelect, r: Seq<STok>)
    requires
        wf_select(q),
        fol(r, 8),
    ensures
        p_select(y_select(q) + r) == Some((q, r)),
        starts(y_select(q) + r, K::Select),
{
    hide(p_opt);
    hide(p_cat);
    hide(p_items);
    hide(p_tail);
    let ft = |t: STableRef| y_tref(t);
    let fj = |j: SJoinItem| y_join(j);
    let a = y_items(q.items);
    let b = y_opt(k(K::From), q.from, ft);
    let c = y_cat(q.joins, fj);
    let d = y_tail(q);
    lemma_assoc(c, d, r);
    lemma_assoc(b, c + d, r);
    lemma_assoc(a, b + (c + d), r);
    let v = y_distinct(q.distinct);
    lemma_assoc(v, a + (b + (c + d)), r);
    lemma_assoc(k(K::Select), v + (a + (b + (c + d))), r);
    let s3 = d + r;
    let s2 = c + s3;
    let s1 = b + s2;
    lemma_tail_complete(q, r);
    lemma_select_head(q.distinct, q.items, s1);
    lemma_joins_fol(q.joins, s3);
    lemma_fol(b, s2, 1);
    lemma_cat_complete::<JoinItem>(Seq::empty(), q.joins, s3, fj);
    assert(Seq::<SJoinItem>::empty() + q.joins =~= q.joins);
    if q.from is None {
        assert(q.joins =~= Seq::empty());
        assert(s2 =~= s3);
        assert(s1 =~= s3);
    }
    lemma_opt_complete::<TableRef>(K::From, q.from, s2, ft);
    lemma_items_complete(q.items, s1);
}

fn parse_select(t: &Vec<Token>, i: usize) -> (r: Option<(Select, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_select(rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_select(rest(t@, i as int)) is None,
        },
{
    hide(p_opt);
    hide(p_cat);
    hide(p_list);
    hide(p_tail);
    if !at(t, i, K::Select) {
        return None;
    }
    let distinct = at(t, i + 1, K::Distinct);
    let i = if distinct { i + 2 } else { i + 1 };
    let (items, i) = if at(t, i, K::Star) {
        let v: Vec<Item> = Vec::new();
        assert(vws(v@) =~= Seq::empty());
        (v, i + 1)
    } else {
        match parse_list::<Item>(t, i) {
            Some(x) => x,
            None => return None,
        }
    };
    let (from, i) = match parse_opt::<TableRef>(K::From, t, i) {
        Some(x) => x,
        None => return None,
    };
    let (joins, i) = if from.is_some() {
        match parse_cat::<JoinItem>(t, i) {
            Some(x) => x,
            None => return None,
        }
    } else {
        let v: Vec<JoinItem> = Vec::new();
        assert(vws(v@) =~= Seq::empty());
        (v, i)
    };
    parse_tail(t, i, distinct, items, from, joins)
}

fn parse_tail(t: &Vec<Token>, i: usize, distinct: bool, items: Vec<Item>, from: Option<TableRef>, joins: Vec<JoinItem>) -> (r: Option<
    (Select, usize),
>)
    requires
        i <= t@.len(),
    ensures
        ({
            let p = p_tail(distinct, vws(items@), ovw(from), vws(joins@), rest(t@, i as int));
            match r {
                Some((v, j)) => i <= j <= t@.len() && p == Some((v@, rest(t@, j as int))),
                None => p is None,
            }
        }),
{
    hide(p_opt);
    hide(p_optl);
    let (wher, i) = match parse_opt::<PExpr>(K::Where, t, i) {
        Some(x) => x,
        None => return None,
    };
    let (group, i) = match parse_optl::<ColRef>(K::Group, K::By, t, i) {
        Some(x) => x,
        None => return None,
    };
    let (having, i) = match parse_opt::<PExpr>(K::Having, t, i) {
        Some(x) => x,
        None => return None,
    };
    let (order, i) = match parse_optl::<OrderItem>(K::Order, K::By, t, i) {
        Some(x) => x,
        None => return None,
    };
    let (limit, i) = match parse_opt::<LimitC>(K::Limit, t, i) {
        Some(x) => x,
        None => return None,
    };
    let q = Select { distinct, items, from, joins, wher, group, having, order, limit };
    proof {
        assert(vws(q.items@) =~= q@.items);
        assert(vws(q.joins@) =~= q@.joins);
        assert(vws(q.group@) =~= q@.group);
        assert(vws(q.order@) =~= q@.order);
    }
    Some((q, i))
}

// ---- statements ----

pub open spec fn p_create(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Create) && starts(s.skip(1), K::Table) && s.len() > 2 && s[2] is Id && starts(s.skip(3), K::LParen) {
        match p_list::<ColDef>(Seq::empty(), s.skip(4)) {
            None => None,
            Some((cols, r)) => match p_cat::<TabCon>(Seq::empty(), r) {
                None => None,
                Some((cons, u)) => if starts(u, K::RParen) {
                    Some((SStmt::Create { name: s[2]->Id_0, cols, cons }, u.skip(1)))
                } else {
                    None
                },
            },
        }
    } else {
        None
    }
}

pub open spec fn p_drop(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Drop) && starts(s.skip(1), K::Table) && s.len() > 2 && s[2] is Id {
        Some((SStmt::Drop { name: s[2]->Id_0 }, s.skip(3)))
    } else {
        None
    }
}

/// From INDEX on.
pub open spec fn p_index(uniq: bool, s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Index) && s.len() > 3 && s[1] is Id && starts(s.skip(2), K::On) && s[3] is Id {
        match p_paren::<Vec<u8>>(s.skip(4)) {
            Some((cols, r)) => Some((SStmt::CreateIndex { name: s[1]->Id_0, table: s[3]->Id_0, cols, uniq }, r)),
            None => None,
        }
    } else {
        None
    }
}

pub open spec fn p_create_index(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if !starts(s, K::Create) {
        None
    } else if starts(s.skip(1), K::Unique) {
        p_index(true, s.skip(2))
    } else {
        p_index(false, s.skip(1))
    }
}

pub open spec fn p_drop_index(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Drop) && starts(s.skip(1), K::Index) && s.len() > 4 && s[2] is Id && starts(s.skip(3), K::On)
        && s[4] is Id {
        Some((SStmt::DropIndex { name: s[2]->Id_0, table: s[4]->Id_0 }, s.skip(5)))
    } else {
        None
    }
}

pub open spec fn p_alter(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Alter) && starts(s.skip(1), K::Table) && s.len() > 2 && s[2] is Id && starts(s.skip(3), K::AddColumn) {
        let word = starts(s.skip(4), K::Column);
        match p_coldef(s.skip(if word { 5 } else { 4 })) {
            Some((col, r)) => Some((SStmt::AddColumn { table: s[2]->Id_0, word, col }, r)),
            None => None,
        }
    } else {
        None
    }
}

pub open spec fn tok_at(s: Seq<STok>, i: int, t: STok) -> bool {
    i < s.len() && s[i] == t
}

pub open spec fn id_at(s: Seq<STok>, i: int) -> bool {
    i < s.len() && s[i] is Id
}

/// The other forms of ALTER TABLE. `RENAME to TO b` renames a column `to`: it has a name more than `RENAME TO b`.
pub open spec fn p_reshape(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if tok_at(s, 0, Tok::K(K::Alter)) && tok_at(s, 1, Tok::K(K::Table)) && id_at(s, 2) {
        let table = s[2]->Id_0;
        let word = tok_at(s, 4, Tok::K(K::Column));
        let k = if word { 5int } else { 4 };
        if tok_at(s, 3, Tok::Id(w_rename())) {
            if tok_at(s, 4, Tok::Id(w_to())) && id_at(s, 5) && !id_at(s, 6) {
                Some((SStmt::Alter { table, act: SAlter::RenameTable(s[5]->Id_0) }, s.skip(6)))
            } else if id_at(s, k) && tok_at(s, k + 1, Tok::Id(w_to())) && id_at(s, k + 2) {
                Some((SStmt::Alter { table, act: SAlter::RenameColumn { word, from: s[k]->Id_0, to: s[k + 2]->Id_0 } }, s.skip(k + 3)))
            } else {
                None
            }
        } else if tok_at(s, 3, Tok::K(K::Drop)) && id_at(s, k) {
            Some((SStmt::Alter { table, act: SAlter::DropColumn { word, col: s[k]->Id_0 } }, s.skip(k + 1)))
        } else {
            None
        }
    } else {
        None
    }
}

pub open spec fn p_alters(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if tok_at(s, 3, Tok::K(K::AddColumn)) {
        p_alter(s)
    } else {
        p_reshape(s)
    }
}

/// From VALUES on.
pub open spec fn p_values(table: Name, cols: Seq<Name>, s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Values) {
        match p_list::<Vec<PExpr>>(Seq::empty(), s.skip(1)) {
            Some((rows, r)) => Some((SStmt::Insert { table, cols, rows }, r)),
            None => None,
        }
    } else {
        None
    }
}

// ---- UNION ----

/// The SELECTs from `s` on, `arms` being those before.
pub open spec fn p_comp(arms: Seq<SArm>, s: Seq<STok>) -> Option<(SComp, Seq<STok>)>
    decreases s.len(),
{
    match p_select(s) {
        None => None,
        Some((q, r)) => if starts(r, K::Union) && r.len() <= s.len() {
            if bare(q) {
                let all = starts(r.skip(1), K::All);
                p_comp(arms.push(SArm { q, all }), r.skip(if all { 2 } else { 1 }))
            } else {
                None
            }
        } else if arms.len() == 0 {
            Some((SComp { arms, q, order: Seq::empty(), limit: None }, r))
        } else {
            Some((SComp { arms, q: SSelect { order: Seq::empty(), limit: None, ..q }, order: q.order, limit: q.limit }, r))
        },
    }
}

spec fn arms_ok(arms: Seq<SArm>) -> bool {
    forall|i: int| 0 <= i < arms.len() ==> wf_select((#[trigger] arms[i]).q) && bare(arms[i].q)
}

proof fn lemma_y_cat_push<V>(s: Seq<V>, x: V, f: spec_fn(V) -> Seq<STok>)
    ensures
        y_cat(s.push(x), f) == y_cat(s, f) + f(x),
    decreases s.len(),
{
    let t = s.push(x);
    if s.len() == 0 {
        assert(t.skip(1) =~= Seq::empty());
        reveal_with_fuel(y_cat, 2);
        assert(f(x) + Seq::<STok>::empty() =~= Seq::<STok>::empty() + f(x));
    } else {
        assert(t[0] == s[0]);
        assert(t.skip(1) =~= s.skip(1).push(x));
        lemma_y_cat_push(s.skip(1), x, f);
        lemma_assoc(f(s[0]), y_cat(s.skip(1), f), f(x));
    }
}

/// The text before `r` with one arm more.
proof fn lemma_arm_text(arms: Seq<SArm>, a: SArm, z: Seq<STok>)
    ensures
        y_cat(arms.push(a), |a: SArm| y_arm(a)) + z == y_cat(arms, |a: SArm| y_arm(a)) + (y_select(a.q) + (seq![Tok::K(K::Union)] + if a.all {
            seq![Tok::K(K::All)] + z
        } else {
            z
        })),
{
    hide(y_select);
    let f = |a: SArm| y_arm(a);
    let u: Seq<STok> = if a.all {
        seq![Tok::K(K::Union), Tok::K(K::All)]
    } else {
        k(K::Union)
    };
    lemma_y_cat_push(arms, a, f);
    lemma_assoc(y_cat(arms, f), y_arm(a), z);
    lemma_assoc(y_select(a.q), u, z);
    if a.all {
        assert(u + z =~= seq![Tok::K(K::Union)] + (seq![Tok::K(K::All)] + z));
    }
}

proof fn lemma_comp_sound(arms: Seq<SArm>, s: Seq<STok>)
    requires
        arms_ok(arms),
    ensures
        p_comp(arms, s) matches Some((c, r)) ==> wf_comp(c) && y_cat(arms, |a: SArm| y_arm(a)) + s == y_comp(c) + r,
    decreases s.len(),
{
    hide(p_select);
    hide(y_select);
    hide(wf_select);
    let f = |a: SArm| y_arm(a);
    lemma_select_sound(s);
    if let Some((q, r)) = p_select(s) {
        if starts(r, K::Union) && r.len() <= s.len() {
            if bare(q) {
                let all = starts(r.skip(1), K::All);
                let a = SArm { q, all };
                let z = r.skip(if all { 2 } else { 1 });
                assert(r =~= seq![Tok::K(K::Union)] + if all { seq![Tok::K(K::All)] + z } else { z });
                lemma_arm_text(arms, a, z);
                lemma_comp_sound(arms.push(a), z);
            }
        } else {
            let (c, _) = p_comp(arms, s)->0;
            if arms.len() > 0 {
                assert(last_text(c) == q);
            }
            lemma_assoc(y_cat(arms, f), y_select(q), r);
        }
    }
}

proof fn lemma_whole_sound(s: Seq<STok>)
    ensures
        p_comp(Seq::empty(), s) matches Some((c, r)) ==> wf_comp(c) && s == y_comp(c) + r,
{
    let e = y_cat(Seq::<SArm>::empty(), |a: SArm| y_arm(a));
    lemma_comp_sound(Seq::empty(), s);
    assert(e + s =~= s);
}

/// `c` from its `i`-th arm on.
proof fn lemma_comp_from(c: SComp, i: int, z: Seq<STok>)
    requires
        wf_comp(c),
        0 <= i <= c.arms.len(),
        fol(z, 9),
    ensures
        p_comp(c.arms.take(i), y_cat(c.arms.skip(i), |a: SArm| y_arm(a)) + (y_select(last_text(c)) + z)) == Some((c, z)),
        starts(y_cat(c.arms.skip(i), |a: SArm| y_arm(a)) + (y_select(last_text(c)) + z), K::Select),
    decreases c.arms.len() - i,
{
    hide(p_select);
    hide(y_select);
    hide(wf_select);
    let f = |a: SArm| y_arm(a);
    let e = y_select(last_text(c)) + z;
    let rest = c.arms.skip(i);
    if i == c.arms.len() {
        assert(rest =~= Seq::empty());
        assert(c.arms.take(i) =~= c.arms);
        assert(y_cat(rest, f) + e =~= e);
        lemma_select_complete(last_text(c), z);
        assert(c.q.order =~= Seq::empty() || c.arms.len() == 0);
    } else {
        let a = c.arms[i];
        let w = y_cat(c.arms.skip(i + 1), f) + e;
        assert(rest.skip(1) =~= c.arms.skip(i + 1));
        assert(c.arms.take(i).push(a) =~= c.arms.take(i + 1));
        lemma_comp_from(c, i + 1, z);
        // the text of the arm, and then `w`
        assert(Seq::<SArm>::empty().push(a) =~= seq![a]);
        lemma_arm_text(Seq::empty(), a, w);
        let u = seq![Tok::K(K::Union)] + if a.all { seq![Tok::K(K::All)] + w } else { w };
        lemma_y_cat_push(Seq::empty(), a, f);
        assert(y_cat(Seq::<SArm>::empty(), f) + y_arm(a) =~= y_arm(a));
        assert(y_cat(Seq::<SArm>::empty(), f) + (y_select(a.q) + u) =~= y_select(a.q) + u);
        lemma_assoc(y_arm(a), y_cat(c.arms.skip(i + 1), f), e);
        assert(y_cat(rest, f) + e == y_select(a.q) + u);
        lemma_select_complete(a.q, u);
        assert(u.skip(1) =~= if a.all { seq![Tok::K(K::All)] + w } else { w });
        assert(u.skip(if a.all { 2 } else { 1 }) =~= w);
        assert(starts(w, K::Select));
        assert(!a.all ==> u.skip(1)[0] == w[0]);
    }
}

proof fn lemma_comp_complete(c: SComp, z: Seq<STok>)
    requires
        wf_comp(c),
        fol(z, 9),
    ensures
        p_comp(Seq::empty(), y_comp(c) + z) == Some((c, z)),
        starts(y_comp(c) + z, K::Select),
{
    hide(y_select);
    hide(wf_select);
    let f = |a: SArm| y_arm(a);
    lemma_comp_from(c, 0, z);
    assert(c.arms.take(0) =~= Seq::empty());
    assert(c.arms.skip(0) =~= c.arms);
    lemma_assoc(y_cat(c.arms, f), y_select(last_text(c)), z);
}

fn parse_comp(t: &Vec<Token>, i: usize) -> (r: Option<(Comp, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_comp(Seq::empty(), rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_comp(Seq::empty(), rest(t@, i as int)) is None,
        },
{
    hide(p_select);
    let mut arms: Vec<Arm> = Vec::new();
    let mut j = i;
    let ghost want = p_comp(Seq::empty(), rest(t@, i as int));
    let ghost f = |x: Arm| x@;
    assert(arms@.map_values(f) =~= Seq::empty());
    loop
        invariant
            i <= j <= t@.len(),
            f == |x: Arm| x@,
            want == p_comp(Seq::empty(), rest(t@, i as int)),
            want == p_comp(arms@.map_values(f), rest(t@, j as int)),
        decreases t@.len() - j,
    {
        let ghost s = rest(t@, j as int);
        let (q, e) = match parse_select(t, j) {
            None => return None,
            Some(x) => x,
        };
        let ghost r = rest(t@, e as int);
        let ghost was = arms@.map_values(f);
        if !at(t, e, K::Union) {
            let none: Vec<OrderItem> = Vec::new();
            assert(none@.map_values(|x: OrderItem| x@) =~= Seq::empty());
            let c = if arms.len() == 0 {
                Comp { arms, q, order: none, limit: None }
            } else {
                let Select { distinct, items, from, joins, wher, group, having, order, limit } = q;
                Comp { arms, q: Select { distinct, items, from, joins, wher, group, having, order: none, limit: None }, order, limit }
            };
            return Some((c, e));
        }
        if q.order.len() > 0 || q.limit.is_some() {
            return None;
        }
        let all = at(t, e + 1, K::All);
        assert(r.skip(1) =~= rest(t@, e + 1));
        let a = Arm { q, all };
        arms.push(a);
        assert(arms@.map_values(f) =~= was.push(a@));
        assert(all ==> r.skip(2) =~= rest(t@, e + 2));
        j = if all { e + 2 } else { e + 1 };
    }
}

/// From VALUES or SELECT on.
pub open spec fn p_source(table: Name, cols: Seq<Name>, s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Select) {
        match p_comp(Seq::empty(), s) {
            Some((q, r)) => Some((SStmt::InsertSelect { table, cols, q }, r)),
            None => None,
        }
    } else {
        p_values(table, cols, s)
    }
}

pub open spec fn p_insert(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Insert) && starts(s.skip(1), K::Into) && s.len() > 2 && s[2] is Id {
        if starts(s.skip(3), K::LParen) {
            match p_paren::<Vec<u8>>(s.skip(3)) {
                Some((cols, r)) => p_source(s[2]->Id_0, cols, r),
                None => None,
            }
        } else {
            p_source(s[2]->Id_0, Seq::empty(), s.skip(3))
        }
    } else {
        None
    }
}

/// From DO on.
pub open spec fn p_do(cols: Seq<Name>, s: Seq<STok>) -> Option<(SOn, Seq<STok>)> {
    if s.len() > 1 && s[0] == Tok::Id(w_do()) {
        if s[1] == Tok::Id(w_nothing()) {
            Some((SOn { cols, act: SOnAct::Nothing }, s.skip(2)))
        } else if s[1] == Tok::<Name>::K(K::Update) && starts(s.skip(2), K::Set) {
            match p_list::<SetItem>(Seq::empty(), s.skip(3)) {
                Some((sets, r)) => match p_opt::<PExpr>(K::Where, r) {
                    Some((wher, u)) => Some((SOn { cols, act: SOnAct::Update { sets, wher } }, u)),
                    None => None,
                },
                None => None,
            }
        } else {
            None
        }
    } else {
        None
    }
}

pub open spec fn p_on(s: Seq<STok>) -> Option<(SOn, Seq<STok>)> {
    if starts(s, K::On) && s.len() > 1 && s[1] == Tok::Id(w_conflict()) {
        if starts(s.skip(2), K::LParen) {
            match p_paren::<Vec<u8>>(s.skip(2)) {
                Some((cols, r)) => p_do(cols, r),
                None => None,
            }
        } else {
            p_do(Seq::empty(), s.skip(2))
        }
    } else {
        None
    }
}

pub open spec fn p_upsert(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    match p_insert(s) {
        Some((q, r)) => if starts(r, K::On) {
            match p_on(r) {
                Some((on, u)) => Some((SStmt::Upsert { src: Box::new(q), on }, u)),
                None => None,
            }
        } else {
            Some((q, r))
        },
        None => None,
    }
}

pub open spec fn p_update(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Update) && s.len() > 1 && s[1] is Id && starts(s.skip(2), K::Set) {
        match p_list::<SetItem>(Seq::empty(), s.skip(3)) {
            Some((sets, r)) => match p_opt::<PExpr>(K::Where, r) {
                Some((wher, u)) => Some((SStmt::Update { table: s[1]->Id_0, sets, wher }, u)),
                None => None,
            },
            None => None,
        }
    } else {
        None
    }
}

pub open spec fn p_delete(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if starts(s, K::Delete) && starts(s.skip(1), K::From) && s.len() > 2 && s[2] is Id {
        match p_opt::<PExpr>(K::Where, s.skip(3)) {
            Some((wher, u)) => Some((SStmt::Delete { table: s[2]->Id_0, wher }, u)),
            None => None,
        }
    } else {
        None
    }
}

/// Without `IF [NOT] EXISTS` and RETURNING.
pub open spec fn p_plain(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    if s.len() == 0 {
        None
    } else {
        match s[0] {
            Tok::K(K::Create) => if starts(s.skip(1), K::Index) || starts(s.skip(1), K::Unique) {
                p_create_index(s)
            } else {
                p_create(s)
            },
            Tok::K(K::Drop) => if starts(s.skip(1), K::Index) {
                p_drop_index(s)
            } else {
                p_drop(s)
            },
            Tok::K(K::Alter) => p_alters(s),
            Tok::K(K::Insert) => p_upsert(s),
            Tok::K(K::Select) => match p_comp(Seq::empty(), s) {
                Some((q, r)) => Some((SStmt::Select(q), r)),
                None => None,
            },
            Tok::K(K::Update) => p_update(s),
            Tok::K(K::Delete) => p_delete(s),
            Tok::K(K::Begin) => Some((SStmt::Begin, s.skip(1))),
            Tok::K(K::Commit) => Some((SStmt::Commit, s.skip(1))),
            Tok::K(K::Rollback) => Some((SStmt::Rollback, s.skip(1))),
            _ => None,
        }
    }
}

/// Without `IF [NOT] EXISTS`.
pub open spec fn p_back(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    match p_plain(s) {
        Some((q, r)) => if gives_back(q) && starts(r, K::Returning) {
            match p_items(r.skip(1)) {
                Some((items, u)) => Some((SStmt::Returning { stmt: Box::new(q), items }, u)),
                None => None,
            }
        } else {
            Some((q, r))
        },
        None => None,
    }
}

/// Where `IF [NOT] EXISTS` stands, and how many tokens it is.
pub open spec fn p_if(s: Seq<STok>) -> Option<(int, int)> {
    if tok_at(s, 0, Tok::K(K::Create)) {
        let n = if tok_at(s, 1, Tok::K(K::Unique)) { 3int } else { 2 };
        if tok_at(s, n, Tok::Id(w_if())) && tok_at(s, n + 1, Tok::K(K::Not)) && tok_at(s, n + 2, Tok::K(K::Exists)) {
            Some((n, 3))
        } else {
            None
        }
    } else if tok_at(s, 0, Tok::K(K::Drop)) && tok_at(s, 2, Tok::Id(w_if())) && tok_at(s, 3, Tok::K(K::Exists)) {
        Some((2, 2))
    } else {
        None
    }
}

pub open spec fn p_stmt(s: Seq<STok>) -> Option<(SStmt, Seq<STok>)> {
    match p_if(s) {
        None => p_back(s),
        Some((n, k)) => match p_plain(s.take(n) + s.skip(n + k)) {
            Some((q, r)) => Some((SStmt::IfNeeded { stmt: Box::new(q) }, r)),
            None => None,
        },
    }
}

proof fn lemma_create_sound(s: Seq<STok>)
    ensures
        p_create(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(p_list);
    hide(p_cat);
    if let Some((q, z)) = p_create(s) {
        let fc = |c: SColDef| y_coldef(c);
        let ft = |c: STabCon| y_tabcon(c);
        assert(s.skip(1)[0] == s[1] && s.skip(3)[0] == s[3]);
        let h: Seq<STok> = seq![Tok::K(K::Create), Tok::K(K::Table), s[2], Tok::K(K::LParen)];
        assert(s =~= h + s.skip(4));
        lemma_list0_sound::<ColDef>(s.skip(4), fc);
        let (cols, r) = p_list::<ColDef>(Seq::empty(), s.skip(4))->0;
        lemma_cat_sound::<TabCon>(Seq::empty(), r, ft);
        assert(y_cat(Seq::<STabCon>::empty(), ft) + r =~= r);
        let (cons, u) = p_cat::<TabCon>(Seq::empty(), r)->0;
        lemma_uncons(u);
        assert forall|i: int| 0 <= i < cons.len() implies wf_tabcon(#[trigger] cons[i]) by {
            assert(TabCon::wf(cons[i]));
        }
        assert forall|i: int| 0 <= i < cols.len() implies wf_coldef(#[trigger] cols[i]) by {
            assert(ColDef::wf(cols[i]));
        }
        let c = y_cat(cons, ft);
        lemma_assoc(c, k(K::RParen), z);
        lemma_assoc(y_list(cols, fc), c + k(K::RParen), z);
        lemma_assoc(h, y_list(cols, fc) + (c + k(K::RParen)), z);
    }
}

/// What follows the columns of a table does not go on with their list.
proof fn lemma_cons_after(cons: Seq<STabCon>, z: Seq<STok>)
    ensures
        ({
            let r = y_cat(cons, |c: STabCon| y_tabcon(c)) + (k(K::RParen) + z);
            r.len() > 0 && !more(r) && (r[0] == Tok::<Name>::K(K::Comma) || r[0] == Tok::<Name>::K(K::RParen))
        }),
{
    let ft = |c: STabCon| y_tabcon(c);
    let u = k(K::RParen) + z;
    if cons.len() > 0 {
        let t = y_tabcon(cons[0]);
        let r = y_cat(cons, ft) + u;
        assert(y_cat(cons, ft) == t + y_cat(cons.skip(1), ft));
        assert(r[0] == t[0] && r[1] == t[1]);
    } else {
        assert(y_cat(cons, ft) + u =~= u);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_create_complete(name: Name, cols: Seq<SColDef>, cons: Seq<STabCon>, z: Seq<STok>)
    requires
        wf_stmt(SStmt::Create { name, cols, cons }),
    ensures
        p_create(y_stmt(SStmt::Create { name, cols, cons }) + z) == Some((SStmt::Create { name, cols, cons }, z)),
{
    hide(p_list);
    hide(p_cat);
    hide(y_cat);
    hide(y_list);
    hide(y_coldef);
    hide(y_tabcon);
    hide(more);
    let fc = |c: SColDef| y_coldef(c);
    let ft = |c: STabCon| y_tabcon(c);
    let s = y_stmt(SStmt::Create { name, cols, cons }) + z;
    let c = y_cat(cons, ft);
    let u = k(K::RParen) + z;
    let r = c + u;
    assert(s.skip(1)[0] == s[1] && s.skip(3)[0] == s[3]);
    assert(s.skip(4) =~= y_list(cols, fc) + r);
    assert(u.skip(1) =~= z);
    assert forall|i: int| 0 <= i < cons.len() implies TabCon::wf(#[trigger] cons[i]) by {
        assert(wf_tabcon(cons[i]));
    }
    lemma_cat_complete::<TabCon>(Seq::empty(), cons, u, ft);
    assert(Seq::<STabCon>::empty() + cons =~= cons);
    lemma_cons_after(cons, z);
    assert(all_wf::<ColDef>(cols)) by {
        assert forall|i: int| 0 <= i < cols.len() implies ColDef::wf(#[trigger] cols[i]) by {
            assert(wf_coldef(cols[i]));
        }
    }
    lemma_list0_complete::<ColDef>(cols, r, fc);
}

proof fn lemma_values_sound(table: Name, cols: Seq<Name>, s: Seq<STok>)
    ensures
        p_values(table, cols, s) matches Some((q, r)) ==> (q matches SStmt::Insert { table: t, cols: c, rows } && t == table && c
            == cols && wf_stmt(q) && s == k(K::Values) + y_list(rows, |r: Seq<SExpr>| y_tuple(r)) + r),
{
    if starts(s, K::Values) {
        let f = |r: Seq<SExpr>| y_tuple(r);
        lemma_uncons(s);
        lemma_list0_sound::<Vec<PExpr>>(s.skip(1), f);
        if let Some((rows, r)) = p_list::<Vec<PExpr>>(Seq::empty(), s.skip(1)) {
            lemma_assoc(k(K::Values), y_list(rows, f), r);
            assert forall|i: int| 0 <= i < rows.len() implies wf_tuple(#[trigger] rows[i]) by {
                assert(<Vec<PExpr> as Syn>::wf(rows[i]));
            }
        }
    }
}

/// The text of an INSERT with `z` after it, part by part.
proof fn lemma_insert_text(table: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>>, z: Seq<STok>)
    ensures
        ({
            let v = k(K::Values) + y_list(rows, |r: Seq<SExpr>| y_tuple(r)) + z;
            y_stmt(SStmt::Insert { table, cols, rows }) + z == seq![Tok::K(K::Insert), Tok::K(K::Into), Tok::Id(table)] + if cols.len() == 0 {
                v
            } else {
                y_names(cols) + v
            }
        }),
{
    hide(y_list);
    hide(y_names);
    let h: Seq<STok> = seq![Tok::K(K::Insert), Tok::K(K::Into), Tok::Id(table)];
    let v = k(K::Values) + y_list(rows, |r: Seq<SExpr>| y_tuple(r));
    let cs = if cols.len() == 0 {
        Seq::empty()
    } else {
        y_names(cols)
    };
    lemma_assoc(cs, v, z);
    lemma_assoc(h, cs + v, z);
    if cols.len() == 0 {
        assert(cs + (v + z) =~= v + z);
    }
}

proof fn lemma_insert_select_text(table: Name, cols: Seq<Name>, q: SComp, z: Seq<STok>)
    ensures
        ({
            let v = y_comp(q) + z;
            y_stmt(SStmt::InsertSelect { table, cols, q }) + z == seq![Tok::K(K::Insert), Tok::K(K::Into), Tok::Id(table)] + if cols.len()
                == 0 {
                v
            } else {
                y_names(cols) + v
            }
        }),
{
    hide(y_comp);
    hide(y_names);
    let h: Seq<STok> = seq![Tok::K(K::Insert), Tok::K(K::Into), Tok::Id(table)];
    let v = y_comp(q);
    let cs = if cols.len() == 0 {
        Seq::empty()
    } else {
        y_names(cols)
    };
    lemma_assoc(cs, v, z);
    lemma_assoc(h, cs + v, z);
    if cols.len() == 0 {
        assert(cs + (v + z) =~= v + z);
    }
}

/// `p_source` read the text of `q`, up to `r`.
spec fn source_text(table: Name, cols: Seq<Name>, s: Seq<STok>, q: SStmt, r: Seq<STok>) -> bool {
    &&& wf_stmt(q)
    &&& match q {
        SStmt::Insert { table: t, cols: c, rows } => t == table && c == cols && s == k(K::Values) + y_list(rows, |r: Seq<SExpr>| y_tuple(r)) + r,
        SStmt::InsertSelect { table: t, cols: c, q } => t == table && c == cols && s == y_comp(q) + r,
        _ => false,
    }
}

proof fn lemma_source_sound(table: Name, cols: Seq<Name>, s: Seq<STok>)
    ensures
        p_source(table, cols, s) matches Some((q, r)) ==> source_text(table, cols, s, q, r),
{
    hide(p_values);
    hide(p_comp);
    hide(y_comp);
    hide(wf_comp);
    lemma_values_sound(table, cols, s);
    lemma_whole_sound(s);
}

/// The text of the whole INSERT, from that of its source.
proof fn lemma_source_text(table: Name, cols: Seq<Name>, s: Seq<STok>, q: SStmt, r: Seq<STok>)
    requires
        source_text(table, cols, s, q, r),
    ensures
        wf_stmt(q),
        y_stmt(q) + r == seq![Tok::K(K::Insert), Tok::K(K::Into), Tok::Id(table)] + if cols.len() == 0 {
            s
        } else {
            y_names(cols) + s
        },
{
    hide(y_stmt);
    hide(y_comp);
    hide(wf_stmt);
    match q {
        SStmt::Insert { table: _, cols: _, rows } => lemma_insert_text(table, cols, rows, r),
        SStmt::InsertSelect { table: _, cols: _, q } => lemma_insert_select_text(table, cols, q, r),
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_insert_select_complete(table: Name, cols: Seq<Name>, q: SComp, z: Seq<STok>)
    requires
        wf_stmt(SStmt::InsertSelect { table, cols, q }),
        fol(z, 9),
    ensures
        p_insert(y_stmt(SStmt::InsertSelect { table, cols, q }) + z) == Some((SStmt::InsertSelect { table, cols, q }, z)),
{
    hide(p_paren);
    hide(p_comp);
    hide(p_values);
    hide(y_stmt);
    hide(y_comp);
    hide(wf_comp);
    let s = y_stmt(SStmt::InsertSelect { table, cols, q }) + z;
    let v = y_comp(q) + z;
    lemma_insert_select_text(table, cols, q, z);
    lemma_comp_complete(q, z);
    assert(s.skip(1)[0] == s[1]);
    if cols.len() == 0 {
        assert(s.skip(3) =~= v);
        assert(cols =~= Seq::empty());
    } else {
        assert(s.skip(3) =~= y_names(cols) + v);
        lemma_paren_complete::<Vec<u8>>(cols, v, |n: Name| y_name(n));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_insert_sound(s: Seq<STok>)
    ensures
        p_insert(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(p_source);
    hide(p_paren);
    hide(y_stmt);
    hide(source_text);
    if let Some((q, z)) = p_insert(s) {
        let table = s[2]->Id_0;
        let t = s.skip(3);
        assert(s.skip(1)[0] == s[1]);
        assert(s =~= seq![Tok::K(K::Insert), Tok::K(K::Into), Tok::Id(table)] + t);
        if starts(t, K::LParen) {
            lemma_paren_sound::<Vec<u8>>(t, |n: Name| y_name(n));
            let (cols, r) = p_paren::<Vec<u8>>(t)->0;
            lemma_source_sound(table, cols, r);
            lemma_source_text(table, cols, r, q, z);
        } else {
            lemma_source_sound(table, Seq::empty(), t);
            lemma_source_text(table, Seq::empty(), t, q, z);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_insert_complete(table: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>>, z: Seq<STok>)
    requires
        wf_stmt(SStmt::Insert { table, cols, rows }),
        fol(z, 9),
    ensures
        p_insert(y_stmt(SStmt::Insert { table, cols, rows }) + z) == Some((SStmt::Insert { table, cols, rows }, z)),
{
    hide(p_paren);
    hide(p_list);
    hide(y_stmt);
    let fr = |r: Seq<SExpr>| y_tuple(r);
    let s = y_stmt(SStmt::Insert { table, cols, rows }) + z;
    let v = k(K::Values) + (y_list(rows, fr) + z);
    lemma_assoc(k(K::Values), y_list(rows, fr), z);
    lemma_insert_text(table, cols, rows, z);
    lemma_cons_skip(Tok::K(K::Values), y_list(rows, fr) + z);
    lemma_list0_complete::<Vec<PExpr>>(rows, z, fr);
    assert(s.skip(1)[0] == s[1]);
    if cols.len() == 0 {
        assert(s.skip(3) =~= v);
        assert(cols =~= Seq::empty());
    } else {
        assert(s.skip(3) =~= y_names(cols) + v);
        lemma_paren_complete::<Vec<u8>>(cols, v, |n: Name| y_name(n));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_do_sound(cols: Seq<Name>, s: Seq<STok>)
    ensures
        p_do(cols, s) matches Some((on, r)) ==> wf_on(on) && on.cols == cols && s == seq![Tok::Id(w_do())] + y_act(on.act) + r,
{
    hide(y_expr);
    hide(y_set);
    hide(p_list);
    hide(p_opt);
    if let Some((on, z)) = p_do(cols, s) {
        if s[1] == Tok::Id(w_nothing()) {
            assert(s =~= seq![Tok::Id(w_do())] + y_act(on.act) + z);
        } else {
            let fs = |x: SSetItem| y_set(x);
            assert(s.skip(2)[0] == s[2]);
            let h: Seq<STok> = seq![Tok::Id(w_do()), Tok::K(K::Update), Tok::K(K::Set)];
            assert(s =~= h + s.skip(3));
            lemma_list0_sound::<SetItem>(s.skip(3), fs);
            let (sets, r) = p_list::<SetItem>(Seq::empty(), s.skip(3))->0;
            lemma_opt_sound::<PExpr>(K::Where, r, |e: SExpr| y_expr(e));
            assert forall|i: int| 0 <= i < sets.len() implies wf_set(#[trigger] sets[i]) by {
                assert(SetItem::wf(sets[i]));
            }
            assert(s =~= seq![Tok::Id(w_do())] + y_act(on.act) + z);
        }
    }
}

proof fn lemma_sets_complete(on: SOn, sets: Seq<SSetItem>, wher: Option<SExpr>, z: Seq<STok>)
    requires
        wf_on(on),
        on.act == (SOnAct::Update { sets, wher }),
        fol(z, 10),
    ensures
        p_list::<SetItem>(Seq::empty(), y_list(sets, |x: SSetItem| y_set(x)) + (y_where(wher) + z)) == Some((sets, y_where(wher) + z)),
        p_opt::<PExpr>(K::Where, y_where(wher) + z) == Some((wher, z)),
{
    hide(y_expr);
    hide(y_set);
    hide(p_list);
    hide(p_opt);
    let fs = |x: SSetItem| y_set(x);
    let r = y_where(wher) + z;
    lemma_fol(y_where(wher), z, 3);
    lemma_opt_complete::<PExpr>(K::Where, wher, z, |e: SExpr| y_expr(e));
    lemma_list0_complete::<SetItem>(sets, r, fs);
}

#[verifier::spinoff_prover]
proof fn lemma_do_complete(on: SOn, z: Seq<STok>)
    requires
        wf_on(on),
        fol(z, 10),
    ensures
        p_do(on.cols, seq![Tok::Id(w_do())] + y_act(on.act) + z) == Some((on, z)),
{
    hide(y_expr);
    hide(y_set);
    hide(p_list);
    hide(p_opt);
    let s = seq![Tok::Id(w_do())] + y_act(on.act) + z;
    match on.act {
        SOnAct::Nothing => {
            assert(s.skip(2) =~= z);
        },
        SOnAct::Update { sets, wher } => {
            let r = y_where(wher) + z;
            assert(s[1] != Tok::Id(w_nothing()));
            assert(s.skip(2)[0] == s[2]);
            assert(s.skip(3) =~= y_list(sets, |x: SSetItem| y_set(x)) + r);
            lemma_sets_complete(on, sets, wher, z);
        },
    }
}

/// The text of ON CONFLICT with `z` after it.
proof fn lemma_on_text(on: SOn, z: Seq<STok>)
    ensures
        ({
            let d = seq![Tok::Id(w_do())] + y_act(on.act) + z;
            y_on(on) + z == seq![Tok::K(K::On), Tok::Id(w_conflict())] + if on.cols.len() == 0 {
                d
            } else {
                y_names(on.cols) + d
            }
        }),
{
    hide(y_act);
    hide(y_names);
    let h: Seq<STok> = seq![Tok::K(K::On), Tok::Id(w_conflict())];
    let d = seq![Tok::Id(w_do())] + y_act(on.act);
    let cs = if on.cols.len() == 0 {
        Seq::empty()
    } else {
        y_names(on.cols)
    };
    lemma_assoc(cs, d, z);
    lemma_assoc(h, cs + d, z);
    if on.cols.len() == 0 {
        assert(cs + (d + z) =~= d + z);
    }
}

proof fn lemma_on_sound(s: Seq<STok>)
    ensures
        p_on(s) matches Some((on, r)) ==> wf_on(on) && s == y_on(on) + r,
{
    hide(p_do);
    hide(p_paren);
    hide(y_on);
    hide(wf_on);
    hide(y_act);
    if let Some((on, z)) = p_on(s) {
        let t = s.skip(2);
        assert(s =~= seq![Tok::K(K::On), Tok::Id(w_conflict())] + t);
        if starts(t, K::LParen) {
            lemma_paren_sound::<Vec<u8>>(t, |n: Name| y_name(n));
            let (cols, r) = p_paren::<Vec<u8>>(t)->0;
            lemma_do_sound(cols, r);
        } else {
            lemma_do_sound(Seq::empty(), t);
        }
        lemma_on_text(on, z);
    }
}

proof fn lemma_on_complete(on: SOn, z: Seq<STok>)
    requires
        wf_on(on),
        fol(z, 10),
    ensures
        p_on(y_on(on) + z) == Some((on, z)),
        starts(y_on(on) + z, K::On),
{
    hide(p_do);
    hide(p_paren);
    hide(y_on);
    hide(wf_on);
    hide(y_act);
    hide(y_names);
    let s = y_on(on) + z;
    let d = seq![Tok::Id(w_do())] + y_act(on.act) + z;
    lemma_on_text(on, z);
    lemma_do_complete(on, z);
    if on.cols.len() == 0 {
        assert(s.skip(2) =~= d);
        assert(d[0] == Tok::Id(w_do()));
        assert(on.cols =~= Seq::empty());
    } else {
        assert(s.skip(2) =~= y_names(on.cols) + d);
        lemma_on_names(on.cols, d);
    }
}

/// The columns of ON CONFLICT, whatever follows them.
proof fn lemma_on_names(cols: Seq<Name>, d: Seq<STok>)
    requires
        cols.len() > 0,
    ensures
        p_paren::<Vec<u8>>(y_names(cols) + d) == Some((cols, d)),
        starts(y_names(cols) + d, K::LParen),
{
    lemma_paren_complete::<Vec<u8>>(cols, d, |n: Name| y_name(n));
    assert(p_paren::<Vec<u8>>(y_names(cols) + d) is Some);
}

proof fn lemma_upsert_sound(s: Seq<STok>)
    ensures
        p_upsert(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(p_insert);
    hide(p_on);
    hide(wf_on);
    hide(y_on);
    reveal_with_fuel(y_stmt, 1);
    lemma_insert_sound(s);
    lemma_insert_kind(s);
    if let Some((q, r)) = p_insert(s) {
        lemma_on_sound(r);
        if let Some((on, z)) = p_on(r) {
            lemma_assoc(y_stmt(q), y_on(on), z);
        }
    }
}

proof fn lemma_insert_kind(s: Seq<STok>)
    ensures
        p_insert(s) matches Some((q, r)) ==> q is Insert || q is InsertSelect,
{
    hide(p_paren);
    hide(p_comp);
    hide(p_list);
}

proof fn lemma_upsert_complete(src: SStmt, on: SOn, z: Seq<STok>)
    requires
        wf_stmt(SStmt::Upsert { src: Box::new(src), on }),
        fol(z, 10),
    ensures
        p_upsert(y_stmt(SStmt::Upsert { src: Box::new(src), on }) + z) == Some((SStmt::Upsert { src: Box::new(src), on }, z)),
{
    hide(p_insert);
    hide(p_on);
    hide(wf_on);
    hide(y_on);
    let r = y_on(on) + z;
    lemma_assoc(y_stmt(src), y_on(on), z);
    lemma_on_complete(on, z);
    lemma_plain_insert_complete(src, r);
}

proof fn lemma_insert_first(src: SStmt)
    requires
        src is Insert || src is InsertSelect,
    ensures
        starts(y_stmt(src), K::Insert),
{
}

proof fn lemma_plain_insert_complete(src: SStmt, r: Seq<STok>)
    requires
        wf_stmt(src),
        src is Insert || src is InsertSelect,
        fol(r, 9),
    ensures
        p_insert(y_stmt(src) + r) == Some((src, r)),
{
    hide(p_insert);
    hide(y_stmt);
    hide(wf_stmt);
    match src {
        SStmt::Insert { table, cols, rows } => lemma_insert_complete(table, cols, rows, r),
        SStmt::InsertSelect { table, cols, q } => lemma_insert_select_complete(table, cols, q, r),
        _ => {},
    }
}

proof fn lemma_update_sound(s: Seq<STok>)
    ensures
        p_update(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(y_expr);
    hide(y_set);
    hide(wf_expr);
    if let Some((q, z)) = p_update(s) {
        let fs = |x: SSetItem| y_set(x);
        assert(s.skip(2)[0] == s[2]);
        let h: Seq<STok> = seq![Tok::K(K::Update), s[1], Tok::K(K::Set)];
        assert(s =~= h + s.skip(3));
        lemma_list0_sound::<SetItem>(s.skip(3), fs);
        let (sets, r) = p_list::<SetItem>(Seq::empty(), s.skip(3))->0;
        lemma_opt_sound::<PExpr>(K::Where, r, |e: SExpr| y_expr(e));
        assert forall|i: int| 0 <= i < sets.len() implies wf_set(#[trigger] sets[i]) by {
            assert(SetItem::wf(sets[i]));
        }
        assert(s =~= y_stmt(q) + z);
    }
}

/// The text of an UPDATE in parts.
#[verifier::spinoff_prover]
proof fn lemma_update_text(table: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, z: Seq<STok>)
    ensures
        ({
            let s = y_stmt(SStmt::Update { table, sets, wher }) + z;
            &&& s.len() > 2
            &&& s[0] == Tok::<Name>::K(K::Update)
            &&& s[1] == Tok::Id(table)
            &&& starts(s.skip(2), K::Set)
            &&& s.skip(3) == y_list(sets, |x: SSetItem| y_set(x)) + (y_where(wher) + z)
        }),
{
    hide(y_expr);
    hide(y_set);
    hide(y_where);
    let s = y_stmt(SStmt::Update { table, sets, wher }) + z;
    let l = y_list(sets, |x: SSetItem| y_set(x));
    assert(s.skip(2)[0] == s[2]);
    assert(s.skip(3) =~= l + (y_where(wher) + z));
}

#[verifier::spinoff_prover]
proof fn lemma_update_complete(table: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, z: Seq<STok>)
    requires
        wf_stmt(SStmt::Update { table, sets, wher }),
        fol(z, 9),
    ensures
        p_update(y_stmt(SStmt::Update { table, sets, wher }) + z) == Some((SStmt::Update { table, sets, wher }, z)),
{
    hide(y_stmt);
    let fs = |x: SSetItem| y_set(x);
    let r = y_where(wher) + z;
    lemma_update_text(table, sets, wher, z);
    lemma_fol(y_where(wher), z, 3);
    lemma_opt_complete::<PExpr>(K::Where, wher, z, |e: SExpr| y_expr(e));
    lemma_list0_complete::<SetItem>(sets, r, fs);
}

proof fn lemma_drops_sound(s: Seq<STok>)
    requires
        s.len() > 0,
    ensures
        p_drop(s) matches Some((q, r)) ==> s[0] == Tok::<Name>::K(K::Drop) ==> wf_stmt(q) && s == y_stmt(q) + r,
        starts(s.skip(1), K::Index) ==> (p_drop_index(s) matches Some((q, r)) ==> s[0] == Tok::<Name>::K(K::Drop) ==> wf_stmt(q) && s == y_stmt(q) + r),
{
    if let Some((q, r)) = p_drop(s) {
        assert(s.skip(1)[0] == s[1]);
        if s[0] == Tok::<Name>::K(K::Drop) {
            assert(s =~= y_stmt(q) + r);
        }
    }
    if starts(s.skip(1), K::Index) {
        if let Some((q, r)) = p_drop_index(s) {
            assert(s.skip(1)[0] == s[1]);
            assert(s.skip(3)[0] == s[3]);
            if s[0] == Tok::<Name>::K(K::Drop) {
                assert(s =~= y_stmt(q) + r);
            }
        }
    }
}

proof fn lemma_delete_sound(s: Seq<STok>)
    requires
        s.len() > 0,
        s[0] == Tok::<Name>::K(K::Delete),
    ensures
        p_delete(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    if let Some((q, r)) = p_delete(s) {
        assert(s.skip(1)[0] == s[1]);
        lemma_opt_sound::<PExpr>(K::Where, s.skip(3), |e: SExpr| y_expr(e));
        let h: Seq<STok> = seq![s[0], s[1], s[2]];
        assert(s =~= h + s.skip(3));
        assert(s =~= y_stmt(q) + r);
    }
}

proof fn lemma_plain_sound(s: Seq<STok>)
    ensures
        p_plain(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(p_create_index);
    hide(p_drop);
    hide(p_drop_index);
    hide(p_delete);
    hide(p_alters);
    hide(p_create);
    hide(p_upsert);
    hide(p_update);
    hide(p_comp);
    hide(y_comp);
    hide(wf_comp);
    if let Some((q, r)) = p_plain(s) {
        match s[0] {
            Tok::K(K::Create) => if starts(s.skip(1), K::Index) || starts(s.skip(1), K::Unique) {
                lemma_create_index_sound(s);
            } else {
                lemma_create_sound(s);
            },
            Tok::K(K::Alter) => lemma_alters_sound(s),
            Tok::K(K::Insert) => lemma_upsert_sound(s),
            Tok::K(K::Update) => lemma_update_sound(s),
            Tok::K(K::Select) => lemma_whole_sound(s),
            Tok::K(K::Drop) => lemma_drops_sound(s),
            Tok::K(K::Delete) => lemma_delete_sound(s),
            Tok::K(K::Begin) | Tok::K(K::Commit) | Tok::K(K::Rollback) => {
                lemma_uncons(s);
            },
            _ => {},
        }
    }
}

proof fn lemma_create_index_sound(s: Seq<STok>)
    ensures
        p_create_index(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(p_paren);
    if let Some((q, r)) = p_create_index(s) {
        assert(s.skip(1)[0] == s[1]);
        let uniq = starts(s.skip(1), K::Unique);
        let a = if uniq { 2int } else { 1int };
        let t = s.skip(a);
        assert(t[0] == s[a] && t.skip(2)[0] == t[2]);
        lemma_paren_sound::<Vec<u8>>(t.skip(4), |n: Name| y_name(n));
        let (cols, _) = p_paren::<Vec<u8>>(t.skip(4))->0;
        let h: Seq<STok> = s.take(a + 4);
        assert(s =~= h + t.skip(4));
        lemma_assoc(h, y_names(cols), r);
        assert(y_stmt(q) =~= h + y_names(cols));
    }
}

proof fn lemma_create_index_complete(name: Name, table: Name, cols: Seq<Name>, uniq: bool, z: Seq<STok>)
    requires
        cols.len() > 0,
    ensures
        ({
            let q = SStmt::CreateIndex { name, table, cols, uniq };
            let s = y_stmt(q) + z;
            &&& p_create_index(s) == Some((q, z))
            &&& starts(s.skip(1), K::Index) || starts(s.skip(1), K::Unique)
        }),
{
    hide(p_paren);
    let s = y_stmt(SStmt::CreateIndex { name, table, cols, uniq }) + z;
    let a = if uniq { 2int } else { 1int };
    let t = s.skip(a);
    assert(s.skip(1)[0] == s[1]);
    assert(t[0] == s[a] && t.skip(2)[0] == t[2]);
    assert(t.skip(4) =~= y_names(cols) + z);
    lemma_paren_complete::<Vec<u8>>(cols, z, |n: Name| y_name(n));
}

proof fn lemma_alters_sound(s: Seq<STok>)
    ensures
        p_alters(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(p_alter);
    hide(p_reshape);
    lemma_alter_sound(s);
    lemma_reshape_sound(s);
}

proof fn lemma_reshape_sound(s: Seq<STok>)
    ensures
        p_reshape(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    if let Some((q, r)) = p_reshape(s) {
        assert(s =~= y_stmt(q) + r);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_reshape_complete(table: Name, act: SAlter, z: Seq<STok>)
    requires
        fol(z, 9),
    ensures
        p_alters(y_stmt(SStmt::Alter { table, act }) + z) == Some((SStmt::Alter { table, act }, z)),
{
    let v = SStmt::Alter { table, act };
    let y = y_stmt(v);
    let s = y + z;
    let n = y.len() as int;
    assert(s.skip(n) =~= z);
    assert(id_at(s, n) ==> s[n] == z[0]);
    assert forall|i: int| 0 <= i < n implies #[trigger] s[i] == y[i] by {
    }
    let h: Seq<STok> = seq![Tok::K(K::Alter), Tok::K(K::Table), Tok::Id(table)];
    let a = y_alter(act);
    assert forall|i: int| 3 <= i < n implies #[trigger] y[i] == a[i - 3] by {
    }
    assert(y[0] == h[0] && y[1] == h[1] && y[2] == h[2]);
    match act {
        SAlter::RenameTable(to) => {
            assert(a.len() == 3 && a[0] == Tok::<Name>::Id(w_rename()) && a[1] == Tok::<Name>::Id(w_to()) && a[2] == Tok::<Name>::Id(to));
        },
        SAlter::RenameColumn { word, from, to } => {
            let k = if word { 2int } else { 1 };
            assert(a.len() == k + 3 && a[0] == Tok::<Name>::Id(w_rename()) && a[k] == Tok::<Name>::Id(from) && a[k + 1] == Tok::<Name>::Id(w_to()) && a[k + 2]
                == Tok::<Name>::Id(to));
            assert(word ==> a[1] == Tok::<Name>::K(K::Column));
        },
        SAlter::DropColumn { word, col } => {
            let k = if word { 2int } else { 1 };
            assert(a.len() == k + 1 && a[0] == Tok::<Name>::K(K::Drop) && a[k] == Tok::<Name>::Id(col));
            assert(word ==> a[1] == Tok::<Name>::K(K::Column));
        },
    }
}

proof fn lemma_alter_sound(s: Seq<STok>)
    ensures
        p_alter(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(y_coldef);
    hide(p_coldef);
    if let Some((q, r)) = p_alter(s) {
        let word = starts(s.skip(4), K::Column);
        let n = if word { 5int } else { 4 };
        ColDef::sound(s.skip(n));
        let col = (p_coldef(s.skip(n))->0).0;
        assert(s.skip(1)[0] == s[1] && s.skip(3)[0] == s[3]);
        if word {
            assert(s.skip(4)[0] == s[4]);
        }
        let h: Seq<STok> = seq![Tok::K(K::Alter), Tok::K(K::Table), s[2], Tok::K(K::AddColumn)] + if word {
            k(K::Column)
        } else {
            Seq::empty()
        };
        assert(s =~= h + s.skip(n));
        lemma_assoc(h, y_coldef(col), r);
    }
}

proof fn lemma_coldef_first(c: SColDef)
    ensures
        y_coldef(c).len() > 0,
        y_coldef(c)[0] == Tok::Id(c.name),
{
}

proof fn lemma_alter_complete(table: Name, word: bool, col: SColDef, z: Seq<STok>)
    requires
        fol(z, 10),
        wf_coldef(col),
    ensures
        p_alters(y_stmt(SStmt::AddColumn { table, word, col }) + z) == Some((SStmt::AddColumn { table, word, col }, z)),
{
    hide(y_coldef);
    hide(p_coldef);
    lemma_coldef_first(col);
    let s = y_stmt(SStmt::AddColumn { table, word, col }) + z;
    let n = if word { 5int } else { 4 };
    let y = y_coldef(col);
    assert(s.skip(1)[0] == s[1] && s.skip(3)[0] == s[3] && s.skip(4)[0] == s[4]);
    assert(!word ==> s[4] == y[0]);
    assert(s.skip(n) =~= y + z);
    ColDef::complete(col, z);
}

proof fn lemma_drop_index_complete(name: Name, table: Name, z: Seq<STok>)
    ensures
        p_drop_index(y_stmt(SStmt::DropIndex { name, table }) + z) == Some((SStmt::DropIndex { name, table }, z)),
        starts((y_stmt(SStmt::DropIndex { name, table }) + z).skip(1), K::Index),
{
    let s = y_stmt(SStmt::DropIndex { name, table }) + z;
    assert(s.skip(1)[0] == s[1] && s.skip(3)[0] == s[3]);
    assert(s.skip(5) =~= z);
}

proof fn lemma_drop_complete(name: Name, z: Seq<STok>)
    ensures
        p_drop(y_stmt(SStmt::Drop { name }) + z) == Some((SStmt::Drop { name }, z)),
{
    let s = y_stmt(SStmt::Drop { name }) + z;
    assert(s.skip(1)[0] == s[1]);
    assert(s.skip(3) =~= z);
}

proof fn lemma_delete_complete(table: Name, wher: Option<SExpr>, z: Seq<STok>)
    requires
        wf_opt(wher),
        fol(z, 9),
    ensures
        p_delete(y_stmt(SStmt::Delete { table, wher }) + z) == Some((SStmt::Delete { table, wher }, z)),
{
    let s = y_stmt(SStmt::Delete { table, wher }) + z;
    assert(s.skip(1)[0] == s[1]);
    assert(s.skip(3) =~= y_where(wher) + z);
    lemma_opt_complete::<PExpr>(K::Where, wher, z, |e: SExpr| y_expr(e));
}

#[verifier::spinoff_prover]
proof fn lemma_plain_complete(q: SStmt, z: Seq<STok>)
    requires
        wf_stmt(q),
        !(q is IfNeeded),
        !(q is Returning),
        fol(z, 10),
    ensures
        p_plain(y_stmt(q) + z) == Some((q, z)),
{
    hide(wf_expr);
    hide(p_alters);
    hide(p_create);
    hide(p_insert);
    hide(p_update);
    hide(p_comp);
    hide(p_delete);
    hide(p_drop);
    hide(p_create_index);
    hide(p_drop_index);
    hide(wf_comp);
    hide(y_comp);
    hide(y_expr);
    hide(y_on);
    hide(y_where);
    hide(y_alter);
    let s = y_stmt(q) + z;
    match q {
        SStmt::Create { name, cols, cons } => {
            lemma_create_complete(name, cols, cons, z);
            assert(s.skip(1)[0] == s[1]);
        },
        SStmt::CreateIndex { name, table, cols, uniq } => {
            lemma_create_index_complete(name, table, cols, uniq, z);
        },
        SStmt::DropIndex { name, table } => {
            lemma_drop_index_complete(name, table, z);
        },
        SStmt::AddColumn { table, word, col } => {
            lemma_alter_complete(table, word, col, z);
        },
        SStmt::Alter { table, act } => {
            lemma_reshape_complete(table, act, z);
        },
        SStmt::Drop { name } => {
            lemma_drop_complete(name, z);
            assert(s.skip(1)[0] == s[1]);
        },
        SStmt::Insert { .. } | SStmt::InsertSelect { .. } => {
            lemma_insert_first(q);
            lemma_plain_insert_complete(q, z);
        },
        SStmt::Upsert { src, on } => {
            lemma_insert_first(*src);
            lemma_upsert_complete(*src, on, z);
        },
        SStmt::Select(x) => {
            lemma_comp_complete(x, z);
        },
        SStmt::Update { table, sets, wher } => {
            lemma_update_complete(table, sets, wher, z);
        },
        SStmt::Delete { table, wher } => {
            lemma_delete_complete(table, wher, z);
        },
        _ => {
            assert(s.skip(1) =~= z);
        },
    }
}

/// What CREATE and DROP make of their first tokens.
proof fn lemma_plain_kind(s: Seq<STok>)
    requires
        s.len() > 0,
        s[0] == Tok::<Name>::K(K::Create) || s[0] == Tok::<Name>::K(K::Drop),
    ensures
        p_plain(s) matches Some((q, r)) ==> {
            &&& s.len() > 2
            &&& makes(q) == (s[0] == Tok::<Name>::K(K::Create))
            &&& q is Create || q is Drop || q is CreateIndex || q is DropIndex
            &&& if_place(q) == if s[0] == Tok::<Name>::K(K::Create) && s[1] == Tok::<Name>::K(K::Unique) { 3int } else { 2 }
            &&& y_stmt(q).len() >= if_place(q)
            &&& !(q is Create) ==> y_stmt(q).len() > 3 || q is Drop && y_stmt(q).len() == 3
        },
{
    hide(p_paren);
    hide(p_list);
    hide(p_cat);
    hide(y_names);
    if s.len() > 1 {
        assert(s.skip(1)[0] == s[1]);
    }
}

proof fn lemma_y_if(q: SStmt)
    ensures
        ({
            let (y, n) = (y_stmt(q), if_place(q));
            y_stmt(SStmt::IfNeeded { stmt: Box::new(q) }) == y.take(n) + (y_if(makes(q)) + y.skip(n))
        }),
        (q is Create || q is Drop || q is CreateIndex || q is DropIndex) && wf_stmt(q) ==> wf_stmt(SStmt::IfNeeded { stmt: Box::new(q) }),
{
    reveal_with_fuel(wf_stmt, 2);
}

/// `s` without the `k` tokens `w` from the `n`-th on is `y` and then `r`.
proof fn lemma_put_in(s: Seq<STok>, y: Seq<STok>, r: Seq<STok>, w: Seq<STok>, n: int, k: int)
    requires
        0 <= n <= y.len(),
        0 <= k == w.len(),
        n + k <= s.len(),
        s.take(n) + s.skip(n + k) == y + r,
        w == s.subrange(n, n + k),
    ensures
        s == y.take(n) + (w + y.skip(n)) + r,
{
    let u = s.take(n) + s.skip(n + k);
    let v = y.take(n) + (w + y.skip(n)) + r;
    assert(u.len() == s.len() - k && v.len() == y.len() + k + r.len());
    assert forall|i: int| 0 <= i < s.len() implies s[i] == v[i] by {
        if i < n {
            assert(u[i] == s[i]);
        } else if i < n + k {
            assert(w[i - n] == s[i]);
        } else {
            assert(u[i - k] == s[i]);
        }
    }
    assert(s =~= v);
}

proof fn lemma_back_sound(s: Seq<STok>)
    ensures
        p_back(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(p_plain);
    hide(p_items);
    hide(y_items);
    lemma_plain_sound(s);
    if let Some((q, r)) = p_plain(s) {
        if gives_back(q) && starts(r, K::Returning) {
            lemma_items_sound(r.skip(1));
            if let Some((items, u)) = p_items(r.skip(1)) {
                lemma_uncons(r);
                lemma_y_back(q, items);
                assert(s =~= y_stmt(q) + (k(K::Returning) + y_items(items)) + u);
            }
        }
    }
}

proof fn lemma_y_back(q: SStmt, items: Seq<SItem>)
    ensures
        y_stmt(SStmt::Returning { stmt: Box::new(q), items }) == y_stmt(q) + (k(K::Returning) + y_items(items)),
        gives_back(q) && wf_stmt(q) && all_wf::<Item>(items) ==> wf_stmt(SStmt::Returning { stmt: Box::new(q), items }),
        wf_stmt(SStmt::Returning { stmt: Box::new(q), items }) ==> gives_back(q) && wf_stmt(q) && all_wf::<Item>(items),
{
    hide(y_items);
    reveal_with_fuel(wf_stmt, 2);
    assert(all_wf::<Item>(items) ==> forall|i: int| 0 <= i < items.len() ==> wf_item(#[trigger] items[i]));
    assert((forall|i: int| 0 <= i < items.len() ==> wf_item(#[trigger] items[i])) ==> all_wf::<Item>(items));
}

proof fn lemma_back_complete(q: SStmt, z: Seq<STok>)
    requires
        wf_stmt(q),
        !(q is IfNeeded),
        fol(z, 11),
    ensures
        p_back(y_stmt(q) + z) == Some((q, z)),
        p_if(y_stmt(q) + z) is None,
{
    hide(p_plain);
    hide(p_items);
    hide(p_if);
    hide(y_items);
    if let SStmt::Returning { stmt: main, items } = q {
        lemma_y_back(*main, items);
        let r = k(K::Returning) + y_items(items) + z;
        assert(y_stmt(q) + z =~= y_stmt(*main) + r);
        assert(r[0] == Tok::<Name>::K(K::Returning));
        assert(r.skip(1) =~= y_items(items) + z);
        lemma_plain_complete(*main, r);
        lemma_no_if(*main, r);
        lemma_items_complete(items, z);
    } else {
        lemma_plain_complete(q, z);
        lemma_no_if(q, z);
    }
}

proof fn lemma_stmt_sound(s: Seq<STok>)
    ensures
        p_stmt(s) matches Some((q, r)) ==> wf_stmt(q) && s == y_stmt(q) + r,
{
    hide(p_plain);
    hide(p_back);
    lemma_back_sound(s);
    if let Some((n, k)) = p_if(s) {
        let u = s.take(n) + s.skip(n + k);
        lemma_plain_sound(u);
        lemma_plain_kind(u);
        assert(u[0] == s[0] && u[1] == s[1]);
        if let Some((q, r)) = p_plain(u) {
            lemma_y_if(q);
            assert(y_if(makes(q)) =~= s.subrange(n, n + k));
            lemma_put_in(s, y_stmt(q), r, y_if(makes(q)), n, k);
        }
    }
}

/// A statement without the words does not look as if it had them.
proof fn lemma_no_if(q: SStmt, z: Seq<STok>)
    requires
        wf_stmt(q),
        !(q is IfNeeded),
        !(q is Returning),
        fol(z, 10),
    ensures
        p_if(y_stmt(q) + z) is None,
{
    hide(p_plain);
    hide(y_names);
    let s = y_stmt(q) + z;
    lemma_plain_complete(q, z);
    if s.len() > 0 && (s[0] == Tok::<Name>::K(K::Create) || s[0] == Tok::<Name>::K(K::Drop)) {
        lemma_plain_kind(s);
        if q is Drop && s.len() > 3 {
            assert(s[3] == z[0]);
        }
    }
}

proof fn lemma_first_word(q: SStmt, z: Seq<STok>)
    requires
        q is Create || q is Drop || q is CreateIndex || q is DropIndex,
    ensures
        y_stmt(q).len() > 0,
        (y_stmt(q) + z)[0] == Tok::<Name>::K(if makes(q) { K::Create } else { K::Drop }),
{
    hide(y_names);
    hide(y_list);
    hide(y_cat);
}

proof fn lemma_if_complete(q: SStmt, z: Seq<STok>)
    requires
        wf_stmt(SStmt::IfNeeded { stmt: Box::new(q) }),
        fol(z, 11),
    ensures
        p_stmt(y_stmt(SStmt::IfNeeded { stmt: Box::new(q) }) + z) == Some((SStmt::IfNeeded { stmt: Box::new(q) }, z)),
{
    hide(p_plain);
    hide(p_back);
    hide(y_stmt);
    let w0 = SStmt::IfNeeded { stmt: Box::new(q) };
    assert(wf_stmt(q) && (q is Create || q is Drop || q is CreateIndex || q is DropIndex));
    let y = y_stmt(q);
    let u = y + z;
    lemma_plain_complete(q, z);
    lemma_first_word(q, z);
    lemma_plain_kind(u);
    let n = if_place(q);
    let w = y_if(makes(q));
    let k = w.len() as int;
    lemma_y_if(q);
    let s = y_stmt(w0) + z;
    assert(s[0] == u[0] && s[1] == u[1]);
    assert(s[n] == w[0] && s[n + 1] == w[1] && s[n + k - 1] == w[k - 1]);
    assert(p_if(s) == Some((n, k)));
    assert(s.take(n) + s.skip(n + k) =~= u);
}

proof fn lemma_stmt_complete(q: SStmt, z: Seq<STok>)
    requires
        wf_stmt(q),
        fol(z, 11),
    ensures
        p_stmt(y_stmt(q) + z) == Some((q, z)),
{
    hide(p_plain);
    hide(p_back);
    if let SStmt::IfNeeded { stmt: main } = q {
        lemma_if_complete(*main, z);
    } else {
        lemma_back_complete(q, z);
    }
}

fn parse_values(table: Vec<u8>, cols: Vec<Vec<u8>>, t: &Vec<Token>, i: usize) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_values(table@, names(cols@), rest(t@, i as int)) == Some(
                (v@, rest(t@, j as int)),
            ),
            None => p_values(table@, names(cols@), rest(t@, i as int)) is None,
        },
{
    if !at(t, i, K::Values) {
        return None;
    }
    match parse_list::<Vec<PExpr>>(t, i + 1) {
        Some((rows, j)) => {
            assert(vws(rows@) =~= rows@.map_values(|r: Vec<PExpr>| exprs(r@)));
            Some((Stmt::Insert { table, cols, rows }, j))
        },
        None => None,
    }
}

fn parse_create(t: &Vec<Token>, i: usize) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_create(rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_create(rest(t@, i as int)) is None,
        },
{
    let ghost s = rest(t@, i as int);
    if !at(t, i, K::Create) || !at(t, i + 1, K::Table) || !(i + 2 < t.len()) {
        return None;
    }
    assert(s[2] == t@[i + 2]@);
    let name = match &t[i + 2] {
        Tok::Id(n) => copy_bytes(n.as_slice()),
        _ => return None,
    };
    if !at(t, i + 3, K::LParen) {
        return None;
    }
    let (cols, j) = match parse_list::<ColDef>(t, i + 4) {
        Some(x) => x,
        None => return None,
    };
    assert(vws(cols@) =~= cols@.map_values(|x: ColDef| x@));
    match parse_cat::<TabCon>(t, j) {
        Some((cons, q)) => {
            assert(vws(cons@) =~= cons@.map_values(|x: TabCon| x@));
            if at(t, q, K::RParen) {
                Some((Stmt::Create { name, cols, cons }, q + 1))
            } else {
                None
            }
        },
        None => None,
    }
}

/// `CREATE [UNIQUE] INDEX name ON table (cols)`, or `DROP INDEX name ON table`; `i` is at INDEX.
fn parse_index(t: &Vec<Token>, i: usize, drop: bool, uniq: bool) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        ({
            let s = rest(t@, i as int);
            let p = if drop {
                if starts(s, K::Index) && s.len() > 3 && s[1] is Id && starts(s.skip(2), K::On) && s[3] is Id {
                    Some((SStmt::DropIndex { name: s[1]->Id_0, table: s[3]->Id_0 }, s.skip(4)))
                } else {
                    None
                }
            } else {
                p_index(uniq, s)
            };
            match r {
                Some((v, j)) => i <= j <= t@.len() && p == Some((v@, rest(t@, j as int))),
                None => p is None,
            }
        }),
{
    let ghost s = rest(t@, i as int);
    if !at(t, i, K::Index) || !(i + 1 < t.len()) || !at(t, i + 2, K::On) || !(i + 3 < t.len()) {
        return None;
    }
    assert(s[1] == t@[i + 1]@);
    assert(s[3] == t@[i + 3]@);
    let name = match &t[i + 1] {
        Tok::Id(n) => copy_bytes(n.as_slice()),
        _ => return None,
    };
    let table = match &t[i + 3] {
        Tok::Id(n) => copy_bytes(n.as_slice()),
        _ => return None,
    };
    if drop {
        return Some((Stmt::DropIndex { name, table }, i + 4));
    }
    match parse_paren::<Vec<u8>>(t, i + 4) {
        Some((cols, j)) => {
            assert(vws(cols@) =~= names(cols@));
            Some((Stmt::CreateIndex { name, table, cols, uniq }, j))
        },
        None => None,
    }
}

fn parse_alter(t: &Vec<Token>, i: usize) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_alter(rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_alter(rest(t@, i as int)) is None,
        },
{
    let ghost s = rest(t@, i as int);
    if !at(t, i, K::Alter) || !at(t, i + 1, K::Table) || !(i + 2 < t.len()) {
        return None;
    }
    assert(s[2] == t@[i + 2]@);
    let table = match &t[i + 2] {
        Tok::Id(n) => copy_bytes(n.as_slice()),
        _ => return None,
    };
    if !at(t, i + 3, K::AddColumn) {
        return None;
    }
    let word = at(t, i + 4, K::Column);
    match ColDef::parse(t, if word { i + 5 } else { i + 4 }) {
        Some((col, j)) => Some((Stmt::AddColumn { table, word, col }, j)),
        None => None,
    }
}

/// The name that is the `i`-th token.
fn name_at(t: &Vec<Token>, i: usize) -> (r: Option<Vec<u8>>)
    ensures
        match r {
            Some(n) => id_at(toks(t@), i as int) && toks(t@)[i as int]->Id_0 == n@,
            None => !id_at(toks(t@), i as int),
        },
{
    if i < t.len() {
        assert(toks(t@)[i as int] == t@[i as int]@);
        match &t[i] {
            Tok::Id(n) => Some(copy_bytes(n.as_slice())),
            _ => None,
        }
    } else {
        None
    }
}

fn parse_alters(t: &Vec<Token>) -> (r: Option<(Stmt, usize)>)
    ensures
        match r {
            Some((v, j)) => j <= t@.len() && p_alters(rest(t@, 0)) == Some((v@, rest(t@, j as int))),
            None => p_alters(rest(t@, 0)) is None,
        },
{
    hide(p_alter);
    hide(p_reshape);
    let ghost s = rest(t@, 0);
    assert(s =~= toks(t@));
    assert(s.len() > 3 ==> s.skip(3)[0] == s[3]);
    if t.len() > 3 && at(t, 3, K::AddColumn) {
        parse_alter(t, 0)
    } else {
        parse_reshape(t)
    }
}

fn parse_reshape(t: &Vec<Token>) -> (r: Option<(Stmt, usize)>)
    ensures
        match r {
            Some((v, j)) => j <= t@.len() && p_reshape(rest(t@, 0)) == Some((v@, rest(t@, j as int))),
            None => p_reshape(rest(t@, 0)) is None,
        },
{
    let ghost s = rest(t@, 0);
    assert(s =~= toks(t@));
    if !at(t, 0, K::Alter) || !at(t, 1, K::Table) {
        return None;
    }
    let table = name_at(t, 2)?;
    let word = t.len() > 4 && at(t, 4, K::Column);
    let k: usize = if word { 5 } else { 4 };
    if word_at(t, 3, b"rename") {
        if word_at(t, 4, b"to") && name_at(t, 6).is_none() {
            if let Some(n) = name_at(t, 5) {
                return Some((Stmt::Alter { table, act: Alter::RenameTable(n) }, 6));
            }
        }
        let from = name_at(t, k)?;
        if !word_at(t, k + 1, b"to") {
            return None;
        }
        let to = name_at(t, k + 2)?;
        Some((Stmt::Alter { table, act: Alter::RenameColumn { word, from, to } }, k + 3))
    } else if at(t, 3, K::Drop) {
        let col = name_at(t, k)?;
        Some((Stmt::Alter { table, act: Alter::DropColumn { word, col } }, k + 1))
    } else {
        None
    }
}

fn parse_source(table: Vec<u8>, cols: Vec<Vec<u8>>, t: &Vec<Token>, i: usize) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_source(table@, names(cols@), rest(t@, i as int)) == Some(
                (v@, rest(t@, j as int)),
            ),
            None => p_source(table@, names(cols@), rest(t@, i as int)) is None,
        },
{
    if at(t, i, K::Select) {
        match parse_comp(t, i) {
            Some((q, j)) => Some((Stmt::InsertSelect { table, cols, q }, j)),
            None => None,
        }
    } else {
        parse_values(table, cols, t, i)
    }
}

fn parse_insert(t: &Vec<Token>, i: usize) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_insert(rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_insert(rest(t@, i as int)) is None,
        },
{
    let ghost s = rest(t@, i as int);
    if !at(t, i, K::Insert) || !at(t, i + 1, K::Into) || !(i + 2 < t.len()) {
        return None;
    }
    assert(s[2] == t@[i + 2]@);
    let table = match &t[i + 2] {
        Tok::Id(n) => copy_bytes(n.as_slice()),
        _ => return None,
    };
    if at(t, i + 3, K::LParen) {
        match parse_paren::<Vec<u8>>(t, i + 3) {
            Some((cols, j)) => {
                assert(vws(cols@) =~= names(cols@));
                parse_source(table, cols, t, j)
            },
            None => None,
        }
    } else {
        let cols: Vec<Vec<u8>> = Vec::new();
        assert(names(cols@) =~= Seq::empty());
        parse_source(table, cols, t, i + 3)
    }
}

fn word_at(t: &Vec<Token>, i: usize, w: &[u8]) -> (b: bool)
    ensures
        b == (i < t@.len() && t@[i as int]@ == Tok::Id(w@)),
{
    if i < t.len() {
        match &t[i] {
            Tok::Id(n) => same(n.as_slice(), w),
            _ => false,
        }
    } else {
        false
    }
}

fn parse_do(cols: Vec<Vec<u8>>, t: &Vec<Token>, i: usize) -> (r: Option<(OnConflict, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_do(names(cols@), rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_do(names(cols@), rest(t@, i as int)) is None,
        },
{
    let ghost s = rest(t@, i as int);
    let n = t.len();
    if !word_at(t, i, b"do") || i + 1 >= n {
        return None;
    }
    assert(s[1] == t@[i + 1]@);
    if word_at(t, i + 1, b"nothing") {
        return Some((OnConflict { cols, act: OnAct::Nothing }, i + 2));
    }
    if !at(t, i + 1, K::Update) || !at(t, i + 2, K::Set) {
        return None;
    }
    let (sets, j) = match parse_list::<SetItem>(t, i + 3) {
        Some(x) => x,
        None => return None,
    };
    assert(vws(sets@) =~= sets@.map_values(|x: SetItem| x@));
    match parse_opt::<PExpr>(K::Where, t, j) {
        Some((wher, q)) => Some((OnConflict { cols, act: OnAct::Update { sets, wher } }, q)),
        None => None,
    }
}

fn parse_on(t: &Vec<Token>, i: usize) -> (r: Option<(OnConflict, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_on(rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_on(rest(t@, i as int)) is None,
        },
{
    hide(p_do);
    let ghost s = rest(t@, i as int);
    if !at(t, i, K::On) || !word_at(t, i + 1, b"conflict") {
        assert(i + 1 < t@.len() ==> s[1] == t@[i + 1]@);
        return None;
    }
    assert(s[1] == t@[i + 1]@);
    if at(t, i + 2, K::LParen) {
        match parse_paren::<Vec<u8>>(t, i + 2) {
            Some((cols, j)) => {
                assert(vws(cols@) =~= names(cols@));
                parse_do(cols, t, j)
            },
            None => None,
        }
    } else {
        let cols: Vec<Vec<u8>> = Vec::new();
        assert(names(cols@) =~= Seq::empty());
        parse_do(cols, t, i + 2)
    }
}

fn parse_upsert(t: &Vec<Token>, i: usize) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_upsert(rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_upsert(rest(t@, i as int)) is None,
        },
{
    hide(p_insert);
    hide(p_on);
    match parse_insert(t, i) {
        Some((q, j)) => if at(t, j, K::On) {
            match parse_on(t, j) {
                Some((on, u)) => Some((Stmt::Upsert { src: Box::new(q), on }, u)),
                None => None,
            }
        } else {
            Some((q, j))
        },
        None => None,
    }
}

fn parse_update(t: &Vec<Token>, i: usize) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => i <= j <= t@.len() && p_update(rest(t@, i as int)) == Some((v@, rest(t@, j as int))),
            None => p_update(rest(t@, i as int)) is None,
        },
{
    let ghost s = rest(t@, i as int);
    if !at(t, i, K::Update) || !(i + 1 < t.len()) {
        return None;
    }
    assert(s[1] == t@[i + 1]@);
    let table = match &t[i + 1] {
        Tok::Id(n) => copy_bytes(n.as_slice()),
        _ => return None,
    };
    if !at(t, i + 2, K::Set) {
        return None;
    }
    let (sets, j) = match parse_list::<SetItem>(t, i + 3) {
        Some(x) => x,
        None => return None,
    };
    assert(vws(sets@) =~= sets@.map_values(|x: SetItem| x@));
    match parse_opt::<PExpr>(K::Where, t, j) {
        Some((wher, q)) => Some((Stmt::Update { table, sets, wher }, q)),
        None => None,
    }
}

fn parse_drop_delete(t: &Vec<Token>, i: usize, del: bool) -> (r: Option<(Stmt, usize)>)
    requires
        i <= t@.len(),
    ensures
        ({
            let s = rest(t@, i as int);
            let p = if del { p_delete(s) } else { p_drop(s) };
            match r {
                Some((v, j)) => i <= j <= t@.len() && p == Some((v@, rest(t@, j as int))),
                None => p is None,
            }
        }),
{
    let ghost s = rest(t@, i as int);
    let a = if del { K::Delete } else { K::Drop };
    let b = if del { K::From } else { K::Table };
    if !at(t, i, a) || !at(t, i + 1, b) || !(i + 2 < t.len()) {
        return None;
    }
    assert(s[2] == t@[i + 2]@);
    let n = match &t[i + 2] {
        Tok::Id(n) => copy_bytes(n.as_slice()),
        _ => return None,
    };
    if !del {
        return Some((Stmt::Drop { name: n }, i + 3));
    }
    match parse_opt::<PExpr>(K::Where, t, i + 3) {
        Some((wher, q)) => Some((Stmt::Delete { table: n, wher }, q)),
        None => None,
    }
}

/// `p_if`
fn find_if(t: &Vec<Token>) -> (r: Option<(usize, usize)>)
    ensures
        match r {
            Some((n, k)) => p_if(toks(t@)) == Some((n as int, k as int)) && n + k <= t@.len(),
            None => p_if(toks(t@)) is None,
        },
{
    let ghost s = toks(t@);
    assert(rest(t@, 0) =~= s);
    assert forall|i: int| 0 <= i < s.len() implies s[i] == t@[i]@ by {
    }
    if t.len() < 4 {
        return None;
    }
    if at(t, 0, K::Create) {
        let n: usize = if at(t, 1, K::Unique) { 3 } else { 2 };
        if word_at(t, n, b"if") && at(t, n + 1, K::Not) && at(t, n + 2, K::Exists) {
            Some((n, 3))
        } else {
            None
        }
    } else if at(t, 0, K::Drop) && word_at(t, 2, b"if") && at(t, 3, K::Exists) {
        Some((2, 2))
    } else {
        None
    }
}

/// The tokens without the `k` from the `n`-th on.
fn cut(t: &Vec<Token>, n: usize, k: usize) -> (r: Vec<Token>)
    requires
        n + k <= t@.len(),
    ensures
        toks(r@) == toks(t@).take(n as int) + toks(t@).skip(n + k),
{
    let mut out: Vec<Token> = Vec::new();
    let mut i = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            n + k <= t@.len(),
            out@.len() == if i <= n { i as int } else if i <= n + k { n as int } else { i - k },
            forall|j: int| 0 <= j < out@.len() ==> (#[trigger] out@[j])@ == t@[if j < n { j } else { j + k }]@,
        decreases t@.len() - i,
    {
        if i < n || i - n >= k {
            out.push(copy_tok(&t[i]));
        }
        i += 1;
    }
    assert(toks(out@) =~= toks(t@).take(n as int) + toks(t@).skip(n + k));
    out
}

fn parse_stmt(t: &Vec<Token>) -> (r: Option<(Stmt, usize)>)
    ensures
        match r {
            Some((v, j)) => j <= t@.len() && p_stmt(toks(t@)) == Some((v@, rest(t@, j as int))),
            None => p_stmt(toks(t@)) is None,
        },
{
    hide(p_plain);
    match find_if(t) {
        None => parse_back(t),
        Some((n, k)) => {
            let u = cut(t, n, k);
            let _len = t.len();
            assert(toks(u@).len() == _len - k);
            match parse_plain(&u) {
                Some((q, j)) => {
                    proof {
                        let s = toks(u@);
                        lemma_plain_sound(s);
                        lemma_plain_kind(s);
                        let y = y_stmt(q@);
                        assert((y + rest(u@, j as int)).len() == s.len());
                        assert(rest(u@, j as int).len() == s.len() - j);
                        assert(rest(u@, j as int) =~= rest(t@, j + k));
                    }
                    Some((Stmt::IfNeeded { stmt: Box::new(q) }, j + k))
                },
                None => None,
            }
        },
    }
}

/// `p_items`
fn parse_items(t: &Vec<Token>, i: usize) -> (r: Option<(Vec<Item>, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((v, j)) => j <= t@.len() && p_items(rest(t@, i as int)) == Some((vws(v@), rest(t@, j as int))),
            None => p_items(rest(t@, i as int)) is None,
        },
{
    if at(t, i, K::Star) {
        let v: Vec<Item> = Vec::new();
        assert(vws(v@) =~= Seq::empty());
        assert(rest(t@, i as int).skip(1) =~= rest(t@, i + 1));
        Some((v, i + 1))
    } else {
        parse_list::<Item>(t, i)
    }
}

fn parse_back(t: &Vec<Token>) -> (r: Option<(Stmt, usize)>)
    ensures
        match r {
            Some((v, j)) => j <= t@.len() && p_back(toks(t@)) == Some((v@, rest(t@, j as int))),
            None => p_back(toks(t@)) is None,
        },
{
    hide(p_plain);
    hide(p_items);
    let (q, j) = match parse_plain(t) {
        Some(x) => x,
        None => return None,
    };
    let back = match &q {
        Stmt::Insert { .. } | Stmt::InsertSelect { .. } | Stmt::Upsert { .. } | Stmt::Update { .. } | Stmt::Delete { .. } => true,
        _ => false,
    };
    if !back || !at(t, j, K::Returning) {
        return Some((q, j));
    }
    assert(rest(t@, j as int).skip(1) =~= rest(t@, j + 1));
    let (items, u) = match parse_items(t, j + 1) {
        Some(x) => x,
        None => return None,
    };
    assert(vws(items@) =~= items@.map_values(|x: Item| x@));
    Some((Stmt::Returning { stmt: Box::new(q), items }, u))
}

fn parse_plain(t: &Vec<Token>) -> (r: Option<(Stmt, usize)>)
    ensures
        match r {
            Some((v, j)) => j <= t@.len() && p_plain(toks(t@)) == Some((v@, rest(t@, j as int))),
            None => p_plain(toks(t@)) is None,
        },
{
    assert(rest(t@, 0) =~= toks(t@));
    if t.len() == 0 {
        return None;
    }
    assert(toks(t@)[0] == t@[0]@);
    match &t[0] {
        Tok::K(kw) => match *kw {
            K::Create => if at(t, 1, K::Index) {
                parse_index(t, 1, false, false)
            } else if at(t, 1, K::Unique) {
                parse_index(t, 2, false, true)
            } else {
                parse_create(t, 0)
            },
            K::Drop => if at(t, 1, K::Index) {
                proof {
                    let s = toks(t@);
                    if s.len() > 4 {
                        assert(s.skip(1).skip(2) =~= s.skip(3));
                        assert(s.skip(1).skip(4) =~= s.skip(5));
                    }
                }
                parse_index(t, 1, true, false)
            } else {
                parse_drop_delete(t, 0, false)
            },
            K::Alter => parse_alters(t),
            K::Insert => parse_upsert(t, 0),
            K::Select => match parse_comp(t, 0) {
                Some((q, j)) => Some((Stmt::Select(q), j)),
                None => None,
            },
            K::Update => parse_update(t, 0),
            K::Delete => parse_drop_delete(t, 0, true),
            K::Begin => Some((Stmt::Begin, 1)),
            K::Commit => Some((Stmt::Commit, 1)),
            K::Rollback => Some((Stmt::Rollback, 1)),
            _ => None,
        },
        _ => None,
    }
}

/// What the tokens `s` say, as a function: `lemma_reads` proves that this is `grammar::says`.
spec fn reads(s: Seq<STok>) -> Option<SStmt> {
    match p_stmt(s) {
        Some((q, r)) => if r.len() == 0 || r == k(K::Semi) {
            Some(q)
        } else {
            None
        },
        None => None,
    }
}

proof fn lemma_reads(s: Seq<STok>, q: SStmt)
    ensures
        reads(s) == Some(q) <==> says(s, q),
{
    if reads(s) == Some(q) {
        lemma_stmt_sound(s);
        let r = (p_stmt(s)->0).1;
        if r.len() == 0 {
            assert(y_stmt(q) + r =~= y_stmt(q));
        }
    }
    if says(s, q) {
        let e = Seq::<STok>::empty();
        assert(y_stmt(q) + e =~= y_stmt(q));
        if s == y_stmt(q) {
            lemma_stmt_complete(q, e);
        } else {
            lemma_stmt_complete(q, k(K::Semi));
        }
    }
}

/// The grammar is unambiguous: a token sequence says at most one statement.
pub proof fn lemma_unambiguous(s: Seq<STok>, a: SStmt, b: SStmt)
    requires
        says(s, a),
        says(s, b),
    ensures
        a == b,
{
    lemma_reads(s, a);
    lemma_reads(s, b);
}

/// Parses one statement: finds the statement the tokens say, or that they say none.
pub fn parse_tokens(t: &Vec<Token>) -> (r: Option<Stmt>)
    ensures
        match r {
            Some(q) => says(toks(t@), q@),
            None => forall|q: SStmt| !says(toks(t@), q),
        },
{
    let ghost s = toks(t@);
    proof {
        assert forall|q: SStmt| says(s, q) implies reads(s) == Some(q) by {
            lemma_reads(s, q);
        }
    }
    match parse_stmt(t) {
        Some((q, j)) => {
            if j == t.len() || (j + 1 == t.len() && at(t, j, K::Semi)) {
                proof {
                    let r = rest(t@, j as int);
                    if j < t@.len() {
                        assert(r =~= k(K::Semi));
                    }
                    lemma_reads(s, q@);
                }
                Some(q)
            } else {
                assert(rest(t@, j as int) != k(K::Semi)) by {
                    if rest(t@, j as int) == k(K::Semi) {
                        assert(k(K::Semi).len() == 1);
                        assert(starts(k(K::Semi), K::Semi));
                    }
                }
                None
            }
        },
        None => None,
    }
}

/// `s` is the text of the statement `q`. One with subqueries is a `With`: `fold` tells them from the rest.
pub open spec fn is_text(s: Seq<u8>, q: SStmt) -> bool {
    lex(s) matches Some(t) && fold(t) matches Some((bodies, flat)) && if bodies.len() == 0 {
        says(flat, q)
    } else {
        q matches SStmt::With { subs, main } && says(flat, *main) && say_subs(bodies, subs)
    }
}

pub open spec fn say_subs(bodies: Seq<SBody>, subs: Seq<SSubQ>) -> bool {
    subs.len() == bodies.len() && forall|i: int| 0 <= i < bodies.len() ==> says_sub(#[trigger] bodies[i], subs[i])
}

/// `s` is the text of the SELECT, or UNION, `c`.
#[verifier::opaque]
pub open spec fn says_select(s: Seq<STok>, c: SComp) -> bool {
    says(s, SStmt::Select(c))
}

pub open spec fn says_sub(b: SBody, s: SSubQ) -> bool
    decreases b,
{
    &&& s.of == b.of
    &&& says_select(b.toks, s.q)
    &&& s.subs.len() == b.subs.len()
    &&& forall|i: int| 0 <= i < b.subs.len() ==> says_sub(#[trigger] b.subs[i], s.subs[i])
}

proof fn lemma_one_sub(b: SBody, p: SSubQ, q: SSubQ)
    requires
        says_sub(b, p),
        says_sub(b, q),
    ensures
        p == q,
    decreases b,
{
    hide(says);
    reveal(says_select);
    lemma_unambiguous(b.toks, SStmt::Select(p.q), SStmt::Select(q.q));
    assert forall|i: int| 0 <= i < b.subs.len() implies p.subs[i] == q.subs[i] by {
        assert(says_sub(b.subs[i], p.subs[i]));
        assert(says_sub(b.subs[i], q.subs[i]));
        lemma_one_sub(b.subs[i], p.subs[i], q.subs[i]);
    }
    assert(p.subs =~= q.subs);
}

/// A text is that of at most one statement.
pub proof fn lemma_one_text(s: Seq<u8>, p: SStmt, q: SStmt)
    requires
        is_text(s, p),
        is_text(s, q),
    ensures
        p == q,
{
    hide(says);
    let (bodies, flat) = fold(lex(s)->0)->0;
    if bodies.len() == 0 {
        lemma_unambiguous(flat, p, q);
    } else {
        lemma_unambiguous(flat, *(p->main), *(q->main));
        let (a, b) = (p->subs, q->subs);
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            assert(says_sub(bodies[i], a[i]));
            assert(says_sub(bodies[i], b[i]));
            lemma_one_sub(bodies[i], a[i], b[i]);
        }
        assert(a =~= b);
    }
}

/// Parses a subquery, with those in it.
fn parse_sub(b: &Body) -> (r: Option<SubQ>)
    ensures
        match r {
            Some(s) => says_sub(bodyv(*b), s@),
            None => forall|s: SSubQ| !says_sub(bodyv(*b), s),
        },
    decreases b,
{
    hide(says);
    proof {
        reveal(says_select);
        lemma_body(*b);
    }
    match parse_tokens(&b.toks) {
        Some(Stmt::Select(q)) => match parse_subs(&b.subs) {
            Some(subs) => {
                let s = SubQ { of: b.of, q, subs };
                proof {
                    lemma_subq(s);
                    assert(say_subs(bodiesv(b.subs@), subqs(subs@)));
                }
                Some(s)
            },
            None => {
                proof {
                    assert forall|s: SSubQ| !says_sub(bodyv(*b), s) by {
                        assert(!say_subs(bodiesv(b.subs@), s.subs));
                    }
                }
                None
            },
        },
        _r => {
            proof {
                assert forall|s: SSubQ| !says_sub(bodyv(*b), s) by {
                    if says_sub(bodyv(*b), s) {
                        if let Some(q) = _r {
                            lemma_unambiguous(toks(b.toks@), q@, SStmt::Select(s.q));
                        }
                    }
                }
            }
            None
        },
    }
}

fn parse_subs(bodies: &Vec<Body>) -> (r: Option<Vec<SubQ>>)
    ensures
        match r {
            Some(v) => say_subs(bodiesv(bodies@), subqs(v@)),
            None => forall|v: Seq<SSubQ>| !say_subs(bodiesv(bodies@), v),
        },
    decreases bodies,
{
    let ghost w = bodiesv(bodies@);
    let mut out: Vec<SubQ> = Vec::new();
    let mut i = 0;
    while i < bodies.len()
        invariant
            i <= bodies@.len(),
            w == bodiesv(bodies@),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> says_sub(w[j], (#[trigger] out@[j])@),
        decreases bodies@.len() - i,
    {
        assert(w[i as int] == bodyv(bodies@[i as int]));
        match parse_sub(&bodies[i]) {
            Some(s) => out.push(s),
            None => {
                proof {
                    assert forall|v: Seq<SSubQ>| !say_subs(w, v) by {
                        if say_subs(w, v) {
                            assert(says_sub(w[i as int], v[i as int]));
                        }
                    }
                }
                return None;
            },
        }
        i += 1;
    }
    assert(forall|j: int| 0 <= j < subqs(out@).len() ==> #[trigger] subqs(out@)[j] == out@[j]@);
    Some(out)
}

/// Parses a text: finds the one statement it is, or that it is none.
pub fn parse(s: &[u8]) -> (r: Option<Stmt>)
    ensures
        match r {
            Some(q) => forall|p: SStmt| is_text(s@, p) <==> p == q@,
            None => forall|p: SStmt| !is_text(s@, p),
        },
{
    hide(says);
    let t = match lex_exec(s) {
        Some(t) => t,
        None => return None,
    };
    let r = parse_lexed(&t);
    proof {
        if let Some(ref q) = r {
            assert forall|p: SStmt| is_text(s@, p) implies p == q@ by {
                lemma_one_text(s@, p, q@);
            }
        }
    }
    r
}

fn parse_lexed(t: &Vec<Token>) -> (r: Option<Stmt>)
    ensures
        forall|s: Seq<u8>| #[trigger]
            lex(s) == Some(toks(t@)) ==> match r {
                Some(q) => is_text(s, q@),
                None => forall|p: SStmt| !is_text(s, p),
            },
{
    hide(says);
    hide(fold);
    if !has_sub(t) {
        proof {
            lemma_fold_plain(toks(t@));
        }
        return parse_tokens(t);
    }
    let (bodies, flat) = match fold_exec(t) {
        Some(x) => x,
        None => return None,
    };
    let main = match parse_tokens(&flat) {
        Some(q) => q,
        None => return None,
    };
    if bodies.len() == 0 {
        return Some(main);
    }
    match parse_subs(&bodies) {
        Some(subs) => Some(Stmt::With { subs, main: Box::new(main) }),
        None => None,
    }
}

} // verus!
