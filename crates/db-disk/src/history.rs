//! The crash-safety theorem over a whole run. `run` drives a log through any operations; whenever a crash comes, and
//! however many more come during recovery, `recover_records` finds a prefix of the records appended that includes every record
//! acknowledged as durable.
#[allow(unused_imports)]
use crate::log::*;
use crate::wal::*;
use dbspec::disk::*;
use vstd::prelude::*;

verus! {

pub enum Op {
    Append(Vec<u8>),
    Sync,
    Reset,
}

/// What the user of a log knows, counted from the last reset.
pub ghost struct Hist {
    /// Records appended, in order.
    pub appended: Records,
    /// How many of them a `sync` that returned has covered.
    pub acked: nat,
}

/// The history after `op` succeeds.
pub open spec fn next(h: Hist, op: Op) -> Hist {
    match op {
        Op::Append(r) => Hist { appended: h.appended.push(r@), acked: h.acked },
        Op::Sync => Hist { appended: h.appended, acked: h.appended.len() },
        Op::Reset => Hist { appended: h.appended.skip(h.acked as int), acked: 0 },
    }
}

/// The history after the first `k` operations.
pub open spec fn after(h: Hist, ops: Seq<Op>, k: nat) -> Hist
    decreases k,
{
    if k == 0 {
        h
    } else {
        next(after(h, ops, (k - 1) as nat), ops[k - 1])
    }
}

/// `r` is a prefix of the records appended that includes every one acknowledged.
pub open spec fn durable_prefix(h: Hist, r: Records) -> bool {
    h.acked <= r.len() <= h.appended.len() && r == h.appended.take(r.len() as int)
}

/// What recovery may yield when the crash comes after history `h`, during `op` if there is one. Only a reset under way may
/// have dropped the acknowledged records, and then all of them.
pub open spec fn legal(h: Hist, op: Option<Op>) -> spec_fn(Records) -> bool {
    |r: Records| durable_prefix(h, r) || (op == Some(Op::Reset) && r.len() == 0)
}

/// After a crash in state `s` recovery finds records that `l` allows, whatever the crash leaves.
pub open spec fn promises(s: DiskState, start: int, end: int, l: spec_fn(Records) -> bool) -> bool {
    forall|img: Image| #[trigger]
        crash_image(s, img) ==> (records_in(img, start, end) matches Some(r) && l(r))
}

/// `post` can be the state of the disk found after a crash in state `s`: every block that was not in flight is as it was and
/// is not in flight. The others may still be, when only the process died.
pub open spec fn crashes_to(s: DiskState, post: DiskState) -> bool {
    &&& disk_wf(post)
    &&& post.blocks.len() == s.blocks.len()
    &&& forall|i: int| 0 <= i < s.blocks.len() && !s.dirty.contains(i) ==> #[trigger] post.blocks[i] == s.blocks[i]
    &&& forall|i: int| #[trigger] post.dirty.contains(i) && 0 <= i < s.blocks.len() ==> s.dirty.contains(i)
}

pub open spec fn hist_of(w: WalView) -> Hist {
    Hist { appended: w.synced + w.buffered, acked: w.synced.len() }
}

/// `trace[from .. to]` are states of the disk from which recovery finds what `l` allows.
pub open spec fn promises_all(
    trace: Seq<DiskState>,
    from: int,
    to: int,
    start: int,
    end: int,
    l: spec_fn(Records) -> bool,
) -> bool {
    forall|t: int| from <= t < to ==> promises(#[trigger] trace[t], start, end, l)
}

proof fn lemma_promises(
    t0: Seq<DiskState>,
    t1: Seq<DiskState>,
    s0: DiskState,
    start: int,
    end: int,
    a: Records,
    b: Records,
    l: spec_fn(Records) -> bool,
)
    requires
        grew(t0, t1, wal_step(s0, start, end, a, b)),
        l(a),
        l(b),
    ensures
        promises_all(t1, t0.len() as int, t1.len() as int, start, end, l),
{
    let p = wal_step(s0, start, end, a, b);
    assert forall|t: int| t0.len() <= t < t1.len() implies promises(#[trigger] t1[t], start, end, l) by {
        assert(p(t1[t]));
    }
}

/// One operation.
fn exec_op<D: Disk>(w: &mut Wal<D>, op: &Op) -> (r: Result<(), WalError>)
    requires
        old(w).wf(),
        !old(w).dead(),
    ensures
        final(w).wf(),
        r is Ok ==> !final(w).dead() && hist_of(final(w)@) == next(hist_of(old(w)@), *op),
        r matches Err(e) ==> final(w).dead() || (e is Full && *op is Append && final(w)@ == old(w)@),
        final(w).start() == old(w).start(),
        final(w).end() == old(w).end(),
        old(w).trace().len() <= final(w).trace().len(),
        forall|k: int| 0 <= k < old(w).trace().len() ==> #[trigger] final(w).trace()[k] == old(w).trace()[k],
        promises_all(
            final(w).trace(),
            old(w).trace().len() as int,
            final(w).trace().len() as int,
            old(w).start(),
            old(w).end(),
            legal(hist_of(old(w)@), Some(*op)),
        ),
{
    let ghost t0 = w.trace();
    let ghost s0 = w.now();
    let ghost (start, end) = (w.start(), w.end());
    let ghost v = w@;
    let ghost h = hist_of(v);
    let ghost l = legal(h, Some(*op));
    let ghost a = v.synced;
    let ghost b = v.synced + v.buffered;
    assert(h.appended.take(a.len() as int) =~= a);
    assert(h.appended.take(b.len() as int) =~= b);
    match op {
        Op::Append(rec) => {
            let r = w.append(rec.as_slice());
            proof {
                if r is Ok {
                    assert(v.synced + v.buffered.push(rec@) =~= h.appended.push(rec@));
                }
            }
            r
        },
        Op::Sync => {
            let r = w.sync();
            proof {
                lemma_promises(t0, w.trace(), s0, start, end, a, b, l);
                if r is Ok {
                    assert(w@.synced + w@.buffered =~= b);
                }
            }
            match r {
                Ok(()) => Ok(()),
                Err(_) => Err(WalError::Io),
            }
        },
        Op::Reset => {
            let r = w.reset();
            proof {
                lemma_promises(t0, w.trace(), s0, start, end, Seq::empty(), a, l);
                if r is Ok {
                    assert(w@.synced + w@.buffered =~= h.appended.skip(h.acked as int));
                }
            }
            match r {
                Ok(()) => Ok(()),
                Err(_) => Err(WalError::Io),
            }
        },
    }
}

/// Runs `ops` in order, up to the first that fails, and returns how many succeeded. `starts[k]` is the length of the trace
/// when operation `k` began, so the states `starts[k] .. starts[k + 1]` are those a crash during operation `k` finds; the
/// theorem says what recovery yields from each. A record too long for the log fails without touching the disk.
pub fn run<D: Disk>(w: &mut Wal<D>, ops: &Vec<Op>) -> (r: (usize, Ghost<Seq<nat>>))
    requires
        old(w).wf(),
        !old(w).dead(),
    ensures
        final(w).wf(),
        r.0 <= ops@.len(),
        r.0 < ops@.len() ==> final(w).dead() || ops@[r.0 as int] is Append,
        !final(w).dead() ==> hist_of(final(w)@) == after(hist_of(old(w)@), ops@, r.0 as nat) && promises(
            final(w).now(),
            old(w).start(),
            old(w).end(),
            legal(hist_of(final(w)@), None),
        ),
        ({
            let (n, starts, trace) = (r.0 as int, r.1@, final(w).trace());
            &&& starts.len() == n + 2
            &&& starts[0] == old(w).trace().len()
            &&& starts[n + 1] == trace.len()
            &&& forall|k: int| 0 <= k <= n ==> #[trigger] starts[k] <= starts[k + 1]
            &&& n == ops@.len() ==> starts[n] == trace.len()
            &&& forall|k: int|
                0 <= k <= n && k < ops@.len() ==> #[trigger] promises_all(
                    trace,
                    starts[k] as int,
                    starts[k + 1] as int,
                    old(w).start(),
                    old(w).end(),
                    legal(after(hist_of(old(w)@), ops@, k as nat), Some(ops@[k])),
                )
        }),
{
    let ghost h0 = hist_of(w@);
    let ghost (start, end) = (w.start(), w.end());
    let ghost mut starts: Seq<nat> = seq![w.trace().len()];
    let mut n: usize = 0;
    while n < ops.len()
        invariant
            w.wf(),
            !w.dead(),
            n <= ops@.len(),
            h0 == hist_of(old(w)@),
            start == old(w).start() == w.start(),
            end == old(w).end() == w.end(),
            hist_of(w@) == after(h0, ops@, n as nat),
            starts.len() == n + 1,
            starts[0] == old(w).trace().len(),
            starts[n as int] == w.trace().len(),
            forall|k: int| 0 <= k < n ==> #[trigger] starts[k] <= starts[k + 1],
            forall|k: int| 0 <= k <= n ==> #[trigger] starts[k] <= w.trace().len(),
            forall|k: int|
                0 <= k < n ==> #[trigger] promises_all(
                    w.trace(),
                    starts[k] as int,
                    starts[k + 1] as int,
                    start,
                    end,
                    legal(after(h0, ops@, k as nat), Some(ops@[k])),
                ),
        decreases ops@.len() - n,
    {
        let ghost t0 = w.trace();
        let ghost s0 = starts;
        let r = exec_op(w, &ops[n]);
        proof {
            let t1 = w.trace();
            starts = starts.push(t1.len());
            assert forall|k: int| 0 <= k <= n implies #[trigger] promises_all(
                t1,
                starts[k] as int,
                starts[k + 1] as int,
                start,
                end,
                legal(after(h0, ops@, k as nat), Some(ops@[k])),
            ) by {
                if k < n {
                    let l = legal(after(h0, ops@, k as nat), Some(ops@[k]));
                    assert(promises_all(t0, s0[k] as int, s0[k + 1] as int, start, end, l));
                    assert(s0[k + 1] <= t0.len());
                    assert forall|t: int| starts[k] <= t < starts[k + 1] implies promises(#[trigger] t1[t], start, end, l) by {
                        assert(t1[t] == t0[t]);
                        assert(promises(t0[t], start, end, l));
                    }
                }
            }
        }
        if r.is_err() {
            proof {
                if !w.dead() {
                    lemma_idle(w);
                }
            }
            return (n, Ghost(starts));
        }
        n += 1;
    }
    proof {
        starts = starts.push(w.trace().len());
        lemma_idle(w);
        assert forall|k: int| 0 <= k <= n && k < ops@.len() implies #[trigger] promises_all(
            w.trace(),
            starts[k] as int,
            starts[k + 1] as int,
            start,
            end,
            legal(after(h0, ops@, k as nat), Some(ops@[k])),
        ) by {}
    }
    (n, Ghost(starts))
}

/// Between operations.
pub proof fn lemma_idle<D: Disk>(w: &Wal<D>)
    requires
        w.wf(),
        !w.dead(),
    ensures
        promises(w.now(), w.start(), w.end(), legal(hist_of(w@), None)),
{
    w.lemma_wf();
    let h = hist_of(w@);
    assert(h.appended.take(w@.synced.len() as int) =~= w@.synced);
}

/// Recovery after a crash in state `s`, from which `l` was promised: what it returns is what `l` allows, it never reports a
/// corrupt log, and a crash on the way finds the promise still kept, so it can be started again any number of times.
pub fn recover_records<D: Disk>(
    dev: D,
    start: u64,
    end: u64,
    Ghost(s): Ghost<DiskState>,
    Ghost(l): Ghost<spec_fn(Records) -> bool>,
) -> (r: Result<(Wal<D>, Vec<Vec<u8>>), WalError>)
    requires
        !dev.failed(),
        dev.trace().len() > 0,
        start < end <= dev.trace().last().blocks.len(),
        crashes_to(s, dev.trace().last()),
        promises(s, start as int, end as int, l),
    ensures
        promises(dev.trace().last(), start as int, end as int, l),
        r matches Ok((w, recs)) ==> {
            &&& w.wf()
            &&& !w.dead()
            &&& w@.synced == recs@.map_values(|x: Vec<u8>| x@)
            &&& w@.buffered.len() == 0
            &&& l(w@.synced)
            &&& promises_all(w.trace(), dev.trace().len() as int, w.trace().len() as int, start as int, end as int, l)
        },
        r matches Err(e) ==> e is Io,
{
    let ghost d = dev.trace().last();
    proof {
        assert forall|img: Image| #[trigger] crash_image(d, img) implies crash_image(s, img) by {
            assert forall|i: int| 0 <= i < img.len() && !s.dirty.contains(i) implies #[trigger] img[i] == s.blocks[i] by {
                assert(post_clean(d, i));
            }
        }
        assert(crash_image(d, d.blocks));
    }
    let r = Wal::open(dev, start, end);
    proof {
        if let Ok((w, _)) = &r {
            assert forall|img: Image| #[trigger] crash_image(w.now(), img) implies img == d.blocks by {
                assert(img =~= d.blocks);
            }
        }
    }
    r
}

spec fn post_clean(d: DiskState, i: int) -> bool {
    !d.dirty.contains(i)
}

} // verus!
