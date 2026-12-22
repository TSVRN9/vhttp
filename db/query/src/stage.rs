//! Filter and project (`sem::steps`), one row at a time.
use crate::eval::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

pub struct Stage {
    pub pred: XExpr,
    pub out: Vec<XExpr>,
    pub cap: Option<u128>,
}

pub open spec fn capv(c: Option<u128>) -> Option<nat> {
    match c {
        Some(n) => Some(n as nat),
        None => None,
    }
}

impl View for Stage {
    type V = SStage;

    open spec fn view(&self) -> SStage {
        SStage { pred: rv(self.pred), out: rvs(self.out@), cap: capv(self.cap) }
    }
}

/// The rows kept so far, or the first error.
pub struct Sink {
    pub rows: Vec<Row>,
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
        let r = Sink { rows: Vec::new(), err: None };
        assert(rows(r.rows@) =~= Seq::empty());
        r
    }

    pub fn done(self) -> (r: Result<Vec<Row>, SqlErr>)
        ensures
            match r {
                Ok(v) => self.acc() == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && v@ == self.rows@,
                Err(e) => self.acc() == Err::<Seq<SRow>, SqlErr>(e),
            },
    {
        match self.err {
            Some(e) => Err(e),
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

pub fn step_exec(q: &Stage, s: &mut Sink, row: &Row)
    requires
        wide(old(s).rows@, q.out@.len()),
    ensures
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
                s.rows.push(o);
                assert(rows(s.rows@) =~= rows(prev).push(vals(o@)));
            },
        },
    }
}

pub fn collect_exec(q: &Stage, src: &Vec<Row>) -> (r: Result<Vec<Row>, SqlErr>)
    ensures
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
        step_exec(q, &mut s, &src[i]);
        i += 1;
    }
    proof {
        if full(q@, s.acc()) {
            lemma_steps_full(q@, s.acc(), w.skip(i as int));
        } else {
            assert(w.skip(i as int).len() == 0);
        }
    }
    s.done()
}

} // verus!
