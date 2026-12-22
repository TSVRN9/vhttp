//! Subqueries. Before parsing, each `( SELECT .. )` is taken out of the statement and one token put in its place, `Tok::Sub(use, k)`
//! for the `k`-th that ends: so the innermost come first, and what is left is a statement without subqueries. The use is what the
//! token before the parenthesis says: `EXISTS`, which goes away, or `IN`, which keeps its parentheses, or else a value.
use crate::ast::*;
use crate::val::copy_bytes;
use vstd::prelude::*;

verus! {

/// The most subqueries in a statement.
pub const MAX_SUBS: usize = 64;

/// A subquery that has not ended, or the statement: its tokens so far, and the parentheses open in it.
pub ghost struct SFrame {
    pub toks: Seq<STok>,
    pub open: nat,
}

pub ghost struct SFold {
    pub subs: Seq<(Use, Seq<STok>)>,
    /// Never empty; the last is the innermost.
    pub stack: Seq<SFrame>,
}

pub open spec fn last_is(s: Seq<STok>, x: K) -> bool {
    s.len() > 0 && s.last() == Tok::<Name>::K(x)
}

/// `s` with the `k`-th subquery after it.
pub open spec fn with_sub(s: Seq<STok>, k: u64) -> (Use, Seq<STok>) {
    if last_is(s, K::Exists) {
        (Use::Exists, s.drop_last().push(Tok::Sub(Use::Exists, k)))
    } else if last_is(s, K::In) {
        (Use::List, s.push(Tok::K(K::LParen)).push(Tok::Sub(Use::List, k)).push(Tok::K(K::RParen)))
    } else {
        (Use::Value, s.push(Tok::Sub(Use::Value, k)))
    }
}

/// One token, `t[0]`.
pub open spec fn fold_step(st: SFold, t: Seq<STok>) -> Option<SFold> {
    let top = st.stack.last();
    let below = st.stack.drop_last();
    let more = SFrame { toks: top.toks.push(t[0]), ..top };
    match t[0] {
        Tok::K(K::LParen) => if t.len() > 1 && t[1] == Tok::<Name>::K(K::Select) {
            Some(SFold { stack: st.stack.push(SFrame { toks: Seq::empty(), open: 0 }), ..st })
        } else {
            Some(SFold { stack: below.push(SFrame { open: top.open + 1, ..more }), ..st })
        },
        Tok::K(K::RParen) => if top.open > 0 {
            Some(SFold { stack: below.push(SFrame { open: (top.open - 1) as nat, ..more }), ..st })
        } else if below.len() == 0 {
            // the parser will refuse it
            Some(SFold { stack: below.push(more), ..st })
        } else if st.subs.len() >= MAX_SUBS {
            None
        } else {
            let (u, s) = with_sub(below.last().toks, st.subs.len() as u64);
            Some(SFold { subs: st.subs.push((u, top.toks)), stack: below.drop_last().push(SFrame { toks: s, ..below.last() }) })
        },
        Tok::K(K::Semi) => if below.len() > 0 {
            None
        } else {
            Some(SFold { stack: below.push(more), ..st })
        },
        _ => Some(SFold { stack: below.push(more), ..st }),
    }
}

pub open spec fn fold_from(st: SFold, t: Seq<STok>) -> Option<SFold>
    decreases t.len(),
{
    if t.len() == 0 {
        Some(st)
    } else {
        match fold_step(st, t) {
            None => None,
            Some(n) => fold_from(n, t.skip(1)),
        }
    }
}

pub open spec fn fold0() -> SFold {
    SFold { subs: Seq::empty(), stack: seq![SFrame { toks: Seq::empty(), open: 0 }] }
}

/// The subqueries of a text, and what is left. `None`: one does not end, or there are too many.
pub open spec fn fold(t: Seq<STok>) -> Option<(Seq<(Use, Seq<STok>)>, Seq<STok>)> {
    match fold_from(fold0(), t) {
        Some(st) => if st.stack.len() == 1 {
            Some((st.subs, st.stack[0].toks))
        } else {
            None
        },
        None => None,
    }
}

// ---- a statement without subqueries is left as it is ----

pub open spec fn no_sub(t: Seq<STok>) -> bool {
    forall|i: int| 0 <= i < t.len() - 1 && #[trigger] t[i] == Tok::<Name>::K(K::LParen) ==> t[i + 1] != Tok::<Name>::K(K::Select)
}

pub proof fn lemma_fold_plain(t: Seq<STok>)
    requires
        no_sub(t),
    ensures
        fold(t) == Some((Seq::<(Use, Seq<STok>)>::empty(), t)),
{
    lemma_plain_from(fold0(), t);
    assert(Seq::<STok>::empty() + t =~= t);
}

proof fn lemma_plain_from(st: SFold, t: Seq<STok>)
    requires
        no_sub(t),
        st.stack.len() == 1,
    ensures
        fold_from(st, t) matches Some(n) && n.subs == st.subs && n.stack.len() == 1 && n.stack[0].toks == st.stack[0].toks + t,
    decreases t.len(),
{
    if t.len() == 0 {
        assert(st.stack[0].toks + t =~= st.stack[0].toks);
    } else {
        let u = t.skip(1);
        assert forall|i: int| 0 <= i < u.len() - 1 && #[trigger] u[i] == Tok::<Name>::K(K::LParen) implies u[i + 1] != Tok::<Name>::K(
            K::Select,
        ) by {
            assert(t[i + 1] == u[i]);
        }
        assert(t[0] == Tok::<Name>::K(K::LParen) && t.len() > 1 ==> t[1] != Tok::<Name>::K(K::Select));
        let n = fold_step(st, t)->0;
        lemma_plain_from(n, u);
        assert(n.stack[0].toks + u =~= st.stack[0].toks + t);
    }
}

// ---- in code ----

pub struct Frame {
    pub toks: Vec<Token>,
    pub open: u64,
}

impl View for Frame {
    type V = SFrame;

    open spec fn view(&self) -> SFrame {
        SFrame { toks: toks(self.toks@), open: self.open as nat }
    }
}

pub open spec fn framesv(s: Seq<Frame>) -> Seq<SFrame> {
    s.map_values(|f: Frame| f@)
}

/// The tokens of a subquery, and its use.
pub type Body = (Use, Vec<Token>);

pub open spec fn bodiesv(s: Seq<Body>) -> Seq<(Use, Seq<STok>)> {
    s.map_values(|b: Body| (b.0, toks(b.1@)))
}

fn put(f: &mut Frame, t: Token)
    ensures
        final(f)@ == (SFrame { toks: old(f)@.toks.push(t@), ..old(f)@ }),
{
    let ghost a = f.toks@;
    f.toks.push(t);
    assert(toks(f.toks@) =~= toks(a).push(t@));
}

fn last_is_exec(v: &Vec<Token>, x: K) -> (r: bool)
    ensures
        r == last_is(toks(v@), x),
{
    if v.len() == 0 {
        return false;
    }
    assert(toks(v@).last() == v@.last()@);
    match &v[v.len() - 1] {
        Tok::K(k) => *k == x,
        _ => false,
    }
}

fn put_sub(f: &mut Frame, k: u64) -> (u: Use)
    ensures
        ({
            let (w, s) = with_sub(old(f)@.toks, k);
            u == w && final(f)@ == (SFrame { toks: s, ..old(f)@ })
        }),
{
    if last_is_exec(&f.toks, K::Exists) {
        let ghost a = f.toks@;
        f.toks.pop();
        assert(toks(f.toks@) =~= toks(a).drop_last());
        put(f, Tok::Sub(Use::Exists, k));
        Use::Exists
    } else if last_is_exec(&f.toks, K::In) {
        put(f, Tok::K(K::LParen));
        put(f, Tok::Sub(Use::List, k));
        put(f, Tok::K(K::RParen));
        Use::List
    } else {
        put(f, Tok::Sub(Use::Value, k));
        Use::Value
    }
}

fn copy_tok(t: &Token) -> (r: Token)
    ensures
        r@ == t@,
{
    match t {
        Tok::K(k) => Tok::K(*k),
        Tok::Id(s) => Tok::Id(copy_bytes(s.as_slice())),
        Tok::Str(s) => Tok::Str(copy_bytes(s.as_slice())),
        Tok::Num(n) => Tok::Num(*n),
        Tok::Param(n) => Tok::Param(*n),
        Tok::Sub(u, k) => Tok::Sub(*u, *k),
    }
}

/// Whether `( SELECT` is in it.
pub fn has_sub(t: &Vec<Token>) -> (r: bool)
    ensures
        !r ==> no_sub(toks(t@)),
{
    let ghost w = toks(t@);
    let mut i = 1;
    while i < t.len()
        invariant
            1 <= i,
            w == toks(t@),
            forall|j: int| 0 <= j < i - 1 && j < w.len() - 1 && #[trigger] w[j] == Tok::<Name>::K(K::LParen) ==> w[j + 1] != Tok::<Name>::K(
                K::Select,
            ),
        decreases t@.len() - i,
    {
        assert(w[i - 1] == t@[i - 1]@ && w[i as int] == t@[i as int]@);
        if matches!(&t[i - 1], Tok::K(K::LParen)) && matches!(&t[i], Tok::K(K::Select)) {
            return true;
        }
        i += 1;
    }
    false
}

/// `fold`
pub fn fold_exec(t: &Vec<Token>) -> (r: Option<(Vec<Body>, Vec<Token>)>)
    ensures
        match r {
            Some((b, m)) => fold(toks(t@)) == Some((bodiesv(b@), toks(m@))),
            None => fold(toks(t@)) is None,
        },
{
    let ghost w = toks(t@);
    let ghost want = fold_from(fold0(), w);
    let mut subs: Vec<Body> = Vec::new();
    let mut below: Vec<Frame> = Vec::new();
    let mut top = Frame { toks: Vec::new(), open: 0 };
    let mut i = 0;
    proof {
        assert(toks(top.toks@) =~= Seq::empty());
        assert(framesv(below@).push(top@) =~= fold0().stack);
        assert(bodiesv(subs@) =~= Seq::empty());
        assert(w.skip(0) =~= w);
    }
    while i < t.len()
        invariant
            i <= t@.len(),
            w == toks(t@),
            top.open <= i,
            forall|j: int| 0 <= j < below@.len() ==> (#[trigger] below@[j]).open <= i,
            want == fold_from(fold0(), w),
            want == fold_from(SFold { subs: bodiesv(subs@), stack: framesv(below@).push(top@) }, w.skip(i as int)),
        decreases t@.len() - i,
    {
        let ghost st = SFold { subs: bodiesv(subs@), stack: framesv(below@).push(top@) };
        let ghost u = w.skip(i as int);
        let ghost n = fold_step(st, u);
        proof {
            assert(u[0] == t@[i as int]@);
            assert(u.skip(1) =~= w.skip(i + 1));
            assert(u.len() > 1 ==> u[1] == t@[i + 1]@);
            assert(st.stack.last() == top@);
            assert(st.stack.drop_last() =~= framesv(below@));
        }
        let x = copy_tok(&t[i]);
        match &t[i] {
            Tok::K(K::LParen) => {
                let sub = i + 1 < t.len() && matches!(&t[i + 1], Tok::K(K::Select));
                if sub {
                    let ghost b0 = below@;
                    let mut f = Frame { toks: Vec::new(), open: 0 };
                    core::mem::swap(&mut top, &mut f);
                    below.push(f);
                    proof {
                        assert(toks(top.toks@) =~= Seq::empty());
                        assert(framesv(below@) =~= framesv(b0).push(f@));
                    }
                } else {
                    put(&mut top, x);
                    top.open = top.open + 1;
                }
            },
            Tok::K(K::RParen) => {
                if top.open > 0 {
                    put(&mut top, x);
                    top.open = top.open - 1;
                } else if below.len() == 0 {
                    put(&mut top, x);
                } else if subs.len() >= MAX_SUBS {
                    return None;
                } else {
                    let ghost (b0, s0) = (below@, subs@);
                    let mut f = below.pop().unwrap();
                    let u = put_sub(&mut f, subs.len() as u64);
                    core::mem::swap(&mut top, &mut f);
                    let g = f;
                    subs.push((u, g.toks));
                    proof {
                        assert(framesv(b0).last() == b0.last()@);
                        assert(framesv(below@) =~= framesv(b0).drop_last());
                        assert(bodiesv(subs@) =~= bodiesv(s0).push((u, toks(g.toks@))));
                    }
                }
            },
            Tok::K(K::Semi) => {
                if below.len() > 0 {
                    return None;
                }
                put(&mut top, x);
            },
            _ => {
                put(&mut top, x);
            },
        }
        assert(n == Some(SFold { subs: bodiesv(subs@), stack: framesv(below@).push(top@) }));
        i += 1;
    }
    assert(w.skip(i as int).len() == 0);
    if below.len() > 0 {
        None
    } else {
        assert(framesv(below@).push(top@)[0] == top@);
        Some((subs, top.toks))
    }
}

} // verus!
