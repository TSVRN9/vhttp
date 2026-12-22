//! Filter and project (`sem::steps`), one row at a time.
use crate::eval::*;
use crate::map::*;
use crate::meter::*;
use crate::pile::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

pub struct Stage<'a> {
    pub pred: XExpr<'a>,
    pub out: Vec<XExpr<'a>>,
    pub cap: Option<u128>,
}

pub open spec fn capv(c: Option<u128>) -> Option<nat> {
    match c {
        Some(n) => Some(n as nat),
        None => None,
    }
}

impl<'a> View for Stage<'a> {
    type V = SStage;

    open spec fn view(&self) -> SStage {
        SStage { pred: rv(self.pred), out: rvs(self.out@), cap: capv(self.cap) }
    }
}

/// The rows kept so far, or the first error.
pub struct Sink {
    pub rows: Pile<Row>,
    pub err: Option<SqlErr>,
}

impl Sink {
    pub open spec fn acc(&self) -> Acc {
        match self.err {
            Some(e) => Err(e),
            None => Ok(rows(self.rows@)),
        }
    }

    pub fn new() -> (r: Sink)
        ensures
            r.acc() == Ok::<Seq<SRow>, SqlErr>(Seq::empty()),
            forall|w: nat| wide(r.rows@, w),
            r.rows@.len() == 0,
    {
        let r = Sink { rows: Pile::new(), err: None };
        assert(rows(r.rows@) =~= Seq::empty());
        r
    }

    /// The rows, or the error and the places that the rows had.
    pub fn done(self) -> (r: Result<Pile<Row>, (SqlErr, Tracked<Room>)>)
        ensures
            match r {
                Ok(v) => self.acc() == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && v@ == self.rows@,
                Err((e, room)) => self.acc() == Err::<Seq<SRow>, SqlErr>(e) && room@.n() == self.rows@.len(),
            },
    {
        match self.err {
            Some(e) => Err((e, self.rows.free())),
            None => Ok(self.rows),
        }
    }
}

pub proof fn lemma_eval_all_len(es: Seq<SRExpr>, row: SRow)
    ensures
        eval_all(es, row) matches Ok(r) ==> r.len() == es.len(),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_eval_all_len(es.drop_last(), row);
    }
}

/// Once the result is settled, further rows change nothing.
pub proof fn lemma_steps_full(q: SStage, acc: Acc, src: Seq<SRow>)
    requires
        full(q, acc),
    ensures
        steps(q, acc, src) == acc,
    decreases src.len(),
{
    if src.len() > 0 {
        lemma_steps_full(q, acc, src.skip(1));
    }
}

pub proof fn lemma_steps_add(q: SStage, acc: Acc, a: Seq<SRow>, b: Seq<SRow>)
    ensures
        steps(q, acc, a + b) == steps(q, steps(q, acc, a), b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).skip(1) =~= a.skip(1) + b);
        lemma_steps_add(q, step(q, acc, a[0]), a.skip(1), b);
    }
}

pub fn full_exec(q: &Stage, s: &Sink) -> (r: bool)
    ensures
        r == full(q@, s.acc()),
{
    if s.err.is_some() {
        return true;
    }
    match q.cap {
        Some(n) => s.rows.len() as u128 >= n,
        None => false,
    }
}

/// `n` more rows are held.
pub open spec fn grown(a: Work, b: Work, n: int) -> bool {
    &&& b == (Work { held: b.held, peak: b.peak, ..a })
    &&& b.held == a.held + n
    &&& a.peak <= b.peak <= most(a.peak, b.held)
}

pub fn step_exec<M: OrderedMap>(m: &mut Meter<M>, q: &Stage, s: &mut Sink, row: &Row)
    requires
        wide(old(s).rows@, q.out@.len()),
    ensures
        same_map(*old(m), *final(m)),
        grown(old(m).work(), final(m).work(), final(s).rows@.len() - old(s).rows@.len()),
        final(s).acc() == step(q@, old(s).acc(), vals(row@)),
        old(s).rows@.len() <= final(s).rows@.len() <= old(s).rows@.len() + 1,
        wide(final(s).rows@, q.out@.len()),
{
    if full_exec(q, s) {
        return;
    }
    match holds_exec(&q.pred, row) {
        Err(e) => {
            s.err = Some(e);
        },
        Ok(false) => {},
        Ok(true) => match eval_all_exec(&q.out, row) {
            Err(e) => {
                s.err = Some(e);
            },
            Ok(o) => {
                let ghost prev = s.rows@;
                proof {
                    lemma_eval_all_len(rvs(q.out@), vals(row@));
                }
                let Tracked(mut place) = m.take(Ghost(1));
                s.rows.push(o, Tracked(&mut place));
                assert(rows(s.rows@) =~= rows(prev).push(vals(o@)));
            },
        },
    }
}

pub fn collect_exec<M: OrderedMap>(m: &mut Meter<M>, q: &Stage, src: &Vec<Row>) -> (r: Result<Pile<Row>, SqlErr>)
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (w0, w1) = (old(m).work(), final(m).work());
            &&& w1 == (Work { held: w1.held, peak: w1.peak, ..w0 })
            &&& w1.held == w0.held + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& w0.peak <= w1.peak <= most(w0.peak, w0.held + src@.len())
        }),
        match r {
            Ok(v) => collect(q@, rows(src@)) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && wide(v@, q.out@.len()) && v@.len() <= src@.len(),
            Err(e) => collect(q@, rows(src@)) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    let mut s = Sink::new();
    let mut i = 0;
    let ghost w = rows(src@);
    assert(w.skip(0) =~= w);
    while i < src.len()
        invariant
            i <= src@.len(),
            w == rows(src@),
            same_map(*old(m), *m),
            m.work() == (Work { held: m.work().held, peak: m.work().peak, ..old(m).work() }),
            m.work().held == old(m).work().held + s.rows@.len(),
            old(m).work().peak <= m.work().peak <= most(old(m).work().peak, old(m).work().held + src@.len()),
            wide(s.rows@, q.out@.len()),
            s.rows@.len() <= i,
            steps(q@, s.acc(), w.skip(i as int)) == collect(q@, w),
        ensures
            steps(q@, s.acc(), w.skip(i as int)) == collect(q@, w),
            i == src@.len() || full(q@, s.acc()),
        decreases src@.len() - i,
    {
        if full_exec(q, &s) {
            break;
        }
        assert(w.skip(i as int).skip(1) =~= w.skip(i + 1));
        assert(w.skip(i as int)[0] == vals(src@[i as int]@));
        step_exec(m, q, &mut s, &src[i]);
        i += 1;
    }
    proof {
        if full(q@, s.acc()) {
            lemma_steps_full(q@, s.acc(), w.skip(i as int));
        } else {
            assert(w.skip(i as int).len() == 0);
        }
    }
    match s.done() {
        Ok(v) => Ok(v),
        Err((e, places)) => {
            m.give(places);
            Err(e)
        },
    }
}

} // verus!
