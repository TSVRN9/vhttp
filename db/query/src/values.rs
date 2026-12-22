//! The values that a subquery gave, in order, so that `x IN (SELECT ..)` finds `x` by halving.
use crate::ast::*;
use crate::bind::Window;
use crate::meter::*;
use crate::pile::*;
use crate::schema::*;
use crate::sem::*;
#[cfg(verus_only)]
use crate::sub::*;
use crate::sort::*;
use crate::val::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

pub open spec fn in_order(s: Seq<SVal>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> val_cmp(#[trigger] s[i], #[trigger] s[j]) != Ordering::Greater
}

pub struct Values {
    list: Vec<Value>,
}

impl View for Values {
    type V = Seq<SVal>;

    closed spec fn view(&self) -> Seq<SVal> {
        vals(self.list@)
    }
}

impl Values {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        in_order(vals(self.list@))
    }

    pub fn new(list: Vec<Value>) -> (r: Self)
        requires
            in_order(vals(list@)),
        ensures
            r@ == vals(list@),
    {
        Values { list }
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self@.len(),
    {
        self.list.len()
    }

    pub fn at(&self, i: usize) -> (v: &Value)
        requires
            i < self@.len(),
        ensures
            v@ == self@[i as int],
    {
        &self.list[i]
    }

    fn has(&self, x: &Value) -> (r: bool)
        ensures
            r == self@.contains(x@),
    {
        proof {
            use_type_invariant(self);
        }
        let ghost s = self@;
        let mut lo = 0;
        let mut hi = self.list.len();
        while lo < hi
            invariant
                lo <= hi <= s.len(),
                s == vals(self.list@),
                in_order(s),
                forall|i: int| 0 <= i < lo ==> #[trigger] s[i] != x@,
                forall|i: int| hi <= i < s.len() ==> #[trigger] s[i] != x@,
            decreases hi - lo,
        {
            let m = lo + (hi - lo) / 2;
            let c = val_cmp_exec(&self.list[m], x);
            assert(s[m as int] == self.list@[m as int]@);
            proof {
                lemma_val_eq(s[m as int], x@);
                lemma_val_flip(s[m as int], x@);
            }
            match c {
                Ordering::Equal => {
                    return true;
                },
                Ordering::Less => {
                    assert forall|i: int| 0 <= i < m + 1 implies #[trigger] s[i] != x@ by {
                        lemma_val_flip(s[i], s[m as int]);
                    }
                    lo = m + 1;
                },
                Ordering::Greater => {
                    assert forall|i: int| m <= i < s.len() implies #[trigger] s[i] != x@ by {
                        lemma_val_flip(s[i], s[m as int]);
                    }
                    hi = m;
                },
            }
        }
        false
    }

    /// `sem::among`
    pub fn among_exec(&self, x: &Value) -> (r: Value)
        ensures
            r@ == among(x@, self@),
    {
        if self.len() == 0 {
            Val::Bool(false)
        } else if matches!(x, Val::Null) {
            Val::Null
        } else if self.has(x) {
            Val::Bool(true)
        } else if self.has(&Val::Null) {
            Val::Null
        } else {
            Val::Bool(false)
        }
    }

    pub fn same(&self, o: &Values) -> (r: bool)
        ensures
            r == (self@ == o@),
    {
        if self.len() != o.len() {
            return false;
        }
        let mut i = 0;
        while i < self.len()
            invariant
                i <= self@.len() == o@.len(),
                forall|j: int| 0 <= j < i ==> self@[j] == o@[j],
            decreases self@.len() - i,
        {
            proof {
                lemma_val_eq(self@[i as int], o@[i as int]);
            }
            if !matches!(val_cmp_exec(self.at(i), o.at(i)), Ordering::Equal) {
                return false;
            }
            i += 1;
        }
        assert(self@ =~= o@);
        true
    }
}

/// `sem::SSub`
pub enum Sub<'a> {
    Known { width: usize, ty: Option<Ty>, vals: Values },
    Each { of: Use, q: &'a Select, subs: Vec<Sub<'a>> },
}

pub open spec fn subv(s: Sub) -> SSub
    decreases s,
{
    match s {
        Sub::Known { width, ty, vals } => SSub::Known { width: width as nat, ty, vals: vals@ },
        Sub::Each { of, q, subs } => SSub::Each {
            of,
            q: q@,
            subs: Seq::new(subs@.len(), |i: int| if 0 <= i < subs@.len() { subv(subs[i]) } else { arbitrary() }),
        },
    }
}

impl<'a> View for Sub<'a> {
    type V = SSub;

    open spec fn view(&self) -> SSub {
        subv(*self)
    }
}

pub open spec fn subsv(s: Seq<Sub>) -> Seq<SSub> {
    s.map_values(|x: Sub| x@)
}

pub proof fn lemma_each(s: Sub)
    ensures
        s matches Sub::Each { of, q, subs } ==> s@ == (SSub::Each { of, q: q@, subs: subsv(subs@) }),
{
    if let Sub::Each { of, q, subs } = s {
        assert(s@->subs =~= subsv(subs@));
    }
}

/// `sem::SLevel`, and those around it.
pub struct Outer<'a> {
    pub up: Option<&'a Outer<'a>>,
    pub scope: &'a Vec<ScopeCol>,
    pub row: &'a Vec<Value>,
}

pub open spec fn outerv(o: Option<&Outer>) -> Seq<SLevel>
    decreases o,
{
    match o {
        None => Seq::empty(),
        Some(o) => outerv(o.up).push(SLevel { scope: scopev(o.scope@), row: vals(o.row@) }),
    }
}

/// `sem::SArgs`
#[derive(Clone, Copy)]
pub struct Args<'a> {
    pub params: &'a Vec<Value>,
    pub subs: &'a Vec<Sub<'a>>,
    pub outer: Option<&'a Outer<'a>>,
}

impl<'a> View for Args<'a> {
    type V = SArgs;

    open spec fn view(&self) -> SArgs {
        SArgs { params: vals(self.params@), subs: subsv(self.subs@), outer: outerv(self.outer) }
    }
}

/// `sem::limited`
pub fn limited_exec(w: Window, u: Use) -> (r: Window)
    ensures
        r@ == (SWindow { take: fewer(w@.take, use_cap(u)), ..w@ }),
{
    let cap = match u {
        Use::Exists => 1,
        Use::Value => 2,
        Use::List => return w,
    };
    let take = match w.take {
        Some(n) => if n <= cap {
            n
        } else {
            cap
        },
        None => cap,
    };
    Window { take: Some(take), ..w }
}

/// `sem::first_vals`; the values take the places of their rows.
pub fn first_vals_exec(t: &mut Tally, rs: Pile<Row>) -> (r: (Values, Tracked<Room>))
    ensures
        r.0@ == first_vals(rows(rs@)),
        r.0@.len() == rs@.len(),
        r.1@.n() == rs@.len(),
        old(t).n() <= final(t).n() <= old(t).n() + sort_cost(rs@.len()),
{
    let mut rs = rs;
    let ghost all = rs@;
    let ghost n = rs@.len();
    let mut back: Pile<Row> = Pile::new();
    let tracked mut free = Room::none();
    assert(rs@ =~= all.take(n as int));
    while rs.len() > 0
        invariant
            free.n() == 0,
            rs@.len() + back@.len() == n == all.len(),
            rs@ == all.take(rs@.len() as int),
            wide(back@, 1),
            forall|i: int| 0 <= i < back@.len() ==> vals(#[trigger] back@[i]@) == first_cells(rows(all))[n - 1 - i],
        decreases rs@.len(),
    {
        let ghost k = rs@.len() - 1;
        let x = rs.pop(Tracked(&mut free)).unwrap();
        assert(rs@ =~= all.take(k));
        assert(x == all[k]);
        assert(rows(all)[k] == vals(x@));
        let v = if x.len() > 0 {
            x[0].copy()
        } else {
            Val::Null
        };
        let mut y: Row = Vec::new();
        y.push(v);
        assert(vals(y@) =~= first_cells(rows(all))[k]);
        back.push(y, Tracked(&mut free));
    }
    let cells = reverse(back, Ghost(1));
    assert(rows(cells@) =~= first_cells(rows(all))) by {
        assert forall|i: int| 0 <= i < n implies rows(cells@)[i] == first_cells(rows(all))[i] by {
            assert(rows(cells@)[i] == rows(back@)[n - 1 - i]);
            assert(rows(back@)[n - 1 - i] == vals(back@[n - 1 - i]@));
        }
    }
    let mut desc: Vec<bool> = Vec::new();
    desc.push(false);
    assert(desc@ =~= seq![false]);
    let cells = sort_exec(t, cells, &desc, Ghost(1));
    let list = firsts(&cells);
    proof {
        let s = rows(cells@);
        lemma_sort(first_cells(rows(all)), seq![false]);
        assert(vals(list@) =~= first_vals(rows(all)));
        assert forall|i: int, j: int| 0 <= i < j < list@.len() implies val_cmp(#[trigger] vals(list@)[i], #[trigger] vals(list@)[j])
            != Ordering::Greater by {
            assert(order_cmp(s[i], s[j], seq![false]) != Ordering::Greater);
            assert(s[i] == vals(cells@[i]@) && s[j] == vals(cells@[j]@));
            reveal_with_fuel(order_cmp, 2);
        }
    }
    let room = cells.free();
    (Values::new(list), room)
}

/// The first value of each row.
fn firsts(cells: &Pile<Row>) -> (r: Vec<Value>)
    requires
        wide(cells@, 1),
    ensures
        vals(r@) == column(rows(cells@), 0),
        r@.len() == cells@.len(),
{
    // as long as the pile, whose places stay with `Sub`
    let mut out: Vec<Value> = Vec::new();
    let mut i = 0;
    while i < cells.len()
        invariant
            i <= cells@.len(),
            wide(cells@, 1),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == rows(cells@)[j][0],
        decreases cells@.len() - i,
    {
        assert(cells@[i as int]@.len() == 1);
        out.push(cells.at(i)[0].copy());
        i += 1;
    }
    assert(vals(out@) =~= column(rows(cells@), 0));
    out
}

} // verus!
