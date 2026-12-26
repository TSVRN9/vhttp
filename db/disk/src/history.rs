//! The crash-safety theorem over a whole run. `run` drives a log through any operations; whenever a crash comes, and
//! however many more come during recovery, `recover` yields exactly the records acknowledged as durable; during a `Sync`,
//! those or all records appended; during a `Turn`, those or the new ones. `recover` finds the records; `resume` puts the log's next
//! generation in their place, after which `run` can go on.
#[allow(unused_imports)]
use crate::disk::*;
use crate::journal::*;
use crate::crc::*;
use crate::part::*;
use crate::wal::*;
use vstd::prelude::*;

verus! {

pub enum Op {
    Append(Vec<u8>),
    Sync,
    /// The log is replaced by one with these records.
    Turn(Vec<Vec<u8>>),
}

pub open spec fn recs_of(v: Vec<Vec<u8>>) -> Records {
    v@.map_values(|x: Vec<u8>| x@)
}

/// What the user of a log knows, counted from the last turn.
pub ghost struct Hist {
    /// Records appended, in order.
    pub appended: Records,
    /// How many of them a `sync` that returned has covered.
    pub acked: nat,
}

/// The history after `op` succeeds.
pub open spec fn after_op(h: Hist, op: Op) -> Hist {
    match op {
        Op::Append(r) => Hist { appended: h.appended.push(r@), acked: h.acked },
        Op::Sync => Hist { appended: h.appended, acked: h.appended.len() },
        Op::Turn(v) => Hist { appended: recs_of(v), acked: recs_of(v).len() },
    }
}

/// The history after the first `k` operations.
pub open spec fn after(h: Hist, ops: Seq<Op>, k: nat) -> Hist
    decreases k,
{
    if k == 0 {
        h
    } else {
        after_op(after(h, ops, (k - 1) as nat), ops[k - 1])
    }
}

/// What recovery may yield when the crash comes after history `h`, during `op` if there is one: the records acknowledged, no
/// more and no less. Only a sync under way may have added the others, and then all of them; only a turn under way may have
/// replaced them, and then all.
pub open spec fn legal(h: Hist, op: Option<Op>) -> spec_fn(Records) -> bool {
    |r: Records|
        {
            ||| r == h.appended.take(h.acked as int)
            ||| op == Some(Op::Sync) && r == h.appended
            ||| op matches Some(Op::Turn(v)) && r == recs_of(v)
        }
}

/// After a crash at this moment recovery succeeds and yields what `l` allows, whatever the crash leaves.
pub open spec fn promises(m: Media, l: spec_fn(Records) -> bool) -> bool {
    forall|img: Image| #[trigger]
        m.crash_image(img) ==> journal_good(img) && forall|r: Records| #[trigger] journal_reads(img, r) ==> l(r)
}

pub open spec fn hist_of(w: WalView) -> Hist {
    Hist { appended: w.synced + w.buffered, acked: w.synced.len() }
}

/// `trace[from .. to]` are states of the device from which recovery of the log on `part` yields what `l` allows.
pub open spec fn promises_all(part: Part, trace: Seq<Media>, from: int, to: int, l: spec_fn(Records) -> bool) -> bool {
    forall|t: int| from <= t < to ==> promises(part.of(#[trigger] trace[t]), l)
}

/// From an operation's `steps` clause to promises about each state it went through.
pub proof fn lemma_promises(part: Part, pre: DiskState, post: DiskState, p: spec_fn(Image) -> bool, l: spec_fn(Records) -> bool)
    requires
        part.ready(pre),
        part.steps(pre, post, p),
        forall|img: Image| #[trigger] p(img) ==> journal_good(img) && forall|r: Records| #[trigger] journal_reads(img, r) ==> l(r),
    ensures
        promises_all(part, post.trace, pre.trace.len() as int, post.trace.len() as int, l),
{
    assert forall|t: int| pre.trace.len() <= t < post.trace.len() implies promises(part.of(#[trigger] post.trace[t]), l) by {
        assert forall|img: Image| #[trigger] part.of(post.trace[t]).crash_image(img) implies journal_good(img) && forall|r: Records|
            #[trigger] journal_reads(img, r) ==> l(r) by {
            assert(p(img));
        }
    }
}

/// What a turn of a log that is `a` for sure leaves.
proof fn lemma_turned(m: Media, a: Records, new: Records)
    requires
        forall|img: Image| #[trigger] m.crash_image(img) ==> journal_yields(img, a, a),
    ensures
        forall|img: Image| #[trigger]
            journal_turns(m, new)(img) ==> journal_good(img) && forall|r: Records| #[trigger] journal_reads(img, r) ==> r == a || r == new,
{
    hide(journal_good);
    hide(journal_reads);
    assert forall|r: Records| #[trigger] journal_could(m, r) implies r == a by {
        let base = choose|base: Image| #[trigger] m.crash_image(base) && journal_reads(base, r);
        assert(journal_yields(base, a, a));
    }
}

/// One operation.
fn exec_op<D: Disk>(w: &mut Journal, dev: &mut D, op: &Op) -> (r: Result<(), WalError>)
    requires
        old(w).inv(old(dev)@),
        old(w).settled(),
        !old(dev)@.dead,
    ensures
        final(w).inv(final(dev)@),
        final(w).part() == old(w).part(),
        r is Ok ==> !final(dev)@.dead && hist_of(final(w)@) == after_op(hist_of(old(w)@), *op),
        r matches Err(e) ==> old(dev)@.faulty || (e is Full && !(*op is Sync)),
        final(w).settled() == old(w).settled(),
        !final(dev)@.dead && r is Err ==> final(w)@ == old(w)@,
        final(dev)@.faulty == old(dev)@.faulty,
        old(dev)@.trace.len() <= final(dev)@.trace.len(),
        final(dev)@.trace.take(old(dev)@.trace.len() as int) == old(dev)@.trace,
        final(dev)@.media == (if final(dev)@.trace.len() == old(dev)@.trace.len() {
            old(dev)@.media
        } else {
            final(dev)@.trace.last()
        }),
        promises_all(
            old(w).part(),
            final(dev)@.trace,
            old(dev)@.trace.len() as int,
            final(dev)@.trace.len() as int,
            legal(hist_of(old(w)@), Some(*op)),
        ),
{
    hide(journal_good);
    hide(journal_reads);
    hide(journal_turns);
    let ghost d0 = dev@;
    let ghost part = w.part();
    proof {
        w.lemma_part(d0);
        w.lemma_quiet(d0);
    }
    let ghost v = w@;
    let ghost h = hist_of(v);
    let ghost l = legal(h, Some(*op));
    let ghost a = v.synced;
    let ghost b = v.synced + v.buffered;
    assert(h.appended.take(a.len() as int) =~= a);
    match op {
        Op::Append(rec) => {
            let r = w.append(rec.as_slice());
            assert(d0.trace.take(d0.trace.len() as int) =~= d0.trace);
            proof {
                if r is Ok {
                    assert(v.synced + v.buffered.push(rec@) =~= h.appended.push(rec@));
                }
            }
            r
        },
        Op::Sync => {
            let r = w.sync(dev);
            proof {
                let p = |img: Image| journal_yields(img, a, b);
                lemma_promises(part, d0, dev@, p, l);
                if r is Ok {
                    assert(w@.synced + w@.buffered =~= b);
                }
            }
            match r {
                Ok(()) => Ok(()),
                Err(_) => Err(WalError::Io),
            }
        },
        Op::Turn(recs) => {
            if recs.len() == 0 || recs[0].len() < 4 || first_four(recs) != next_exec(w.gen_exec()) {
                return Err(WalError::Full);
            }
            let r = w.turn(dev, recs);
            proof {
                let m = part.on(d0);
                let p = journal_turns(m, recs_of(*recs));
                lemma_turned(m, a, recs_of(*recs));
                lemma_promises(part, d0, dev@, p, l);
                if r is Ok {
                    assert(w@.synced + w@.buffered =~= recs_of(*recs));
                }
            }
            r
        },
    }
}

/// The generation the first record names.
fn first_four(recs: &Vec<Vec<u8>>) -> (g: u32)
    requires
        recs@.len() > 0,
        recs@[0]@.len() >= 4,
    ensures
        g == gen_rec(recs_of(*recs)),
{
    let r = &recs[0];
    let w = read_le32(r.as_slice(), 0);
    proof {
        assert(r@.subrange(0, 4) =~= r@.take(4));
        lemma_num4(w);
    }
    w
}

/// The state of a device that was `d` when its trace had `t` entries, `t` counted on the later `trace`.
pub open spec fn before(d: DiskState, trace: Seq<Media>, t: int) -> Media {
    if t == d.trace.len() {
        d.media
    } else {
        trace[t - 1]
    }
}

/// Runs `ops` in order, up to the first that fails, and returns how many succeeded. `starts[k]` is the length of the trace
/// when operation `k` began, so the states `starts[k] .. starts[k + 1]` are those a crash during operation `k` finds; the
/// theorem says what recovery yields from each. `at[k]` is the state operation `k` began in, the last one before those: from
/// there recovery yields exactly what was acknowledged by then, so a crash between two operations is covered too. A record too long for the log fails without
/// touching the device, as does a turn whose first record does not name the next generation.
pub fn run<D: Disk>(w: &mut Journal, dev: &mut D, ops: &Vec<Op>) -> (r: (usize, Ghost<Seq<nat>>, Ghost<Seq<Media>>))
    requires
        old(w).inv(old(dev)@),
        old(w).settled(),
        !old(dev)@.dead,
    ensures
        final(w).inv(final(dev)@),
        final(w).part() == old(w).part(),
        r.0 <= ops@.len(),
        r.0 < ops@.len() ==> old(dev)@.faulty || !(ops@[r.0 as int] is Sync),
        !final(dev)@.dead ==> hist_of(final(w)@) == after(hist_of(old(w)@), ops@, r.0 as nat) && promises(
            old(w).part().on(final(dev)@),
            legal(hist_of(final(w)@), None),
        ),
        ({
            let (n, starts, trace) = (r.0 as int, r.1@, final(dev)@.trace);
            &&& starts.len() == n + 2
            &&& starts[0] == old(dev)@.trace.len()
            &&& starts[n + 1] == trace.len()
            &&& forall|k: int| 0 <= k <= n ==> #[trigger] starts[k] <= starts[k + 1]
            &&& n == ops@.len() ==> starts[n] == trace.len()
            &&& forall|k: int|
                0 <= k <= n && k < ops@.len() ==> #[trigger] promises_all(
                    old(w).part(),
                    trace,
                    starts[k] as int,
                    starts[k + 1] as int,
                    legal(after(hist_of(old(w)@), ops@, k as nat), Some(ops@[k])),
                )
        }),
        ({
            let (n, starts, at, trace) = (r.0 as int, r.1@, r.2@, final(dev)@.trace);
            &&& at.len() == n + 1
            &&& forall|k: int|
                0 <= k <= n ==> #[trigger] at[k] == before(old(dev)@, trace, starts[k] as int) && promises(
                    old(w).part().of(at[k]),
                    legal(after(hist_of(old(w)@), ops@, k as nat), None),
                )
        }),
{
    let ghost h0 = hist_of(w@);
    let ghost mut starts: Seq<nat> = seq![dev@.trace.len()];
    let ghost mut at: Seq<Media> = seq![dev@.media];
    let mut n: usize = 0;
    proof {
        lemma_idle(w, dev@);
    }
    while n < ops.len()
        invariant
            w.inv(dev@),
            w.settled(),
            w.part() == old(w).part(),
            !dev@.dead,
            n <= ops@.len(),
            h0 == hist_of(old(w)@),
            dev@.faulty == old(dev)@.faulty,
            hist_of(w@) == after(h0, ops@, n as nat),
            starts.len() == n + 1,
            starts[0] == old(dev)@.trace.len(),
            starts[n as int] == dev@.trace.len(),
            at.len() == n + 1,
            at[n as int] == dev@.media,
            dev@.media == before(old(dev)@, dev@.trace, dev@.trace.len() as int),
            forall|k: int| 0 <= k <= n ==> old(dev)@.trace.len() <= #[trigger] starts[k],
            forall|k: int|
                0 <= k <= n ==> #[trigger] at[k] == before(old(dev)@, dev@.trace, starts[k] as int) && promises(
                    old(w).part().of(at[k]),
                    legal(after(h0, ops@, k as nat), None),
                ),
            forall|k: int| 0 <= k < n ==> #[trigger] starts[k] <= starts[k + 1],
            forall|k: int| 0 <= k <= n ==> #[trigger] starts[k] <= dev@.trace.len(),
            forall|k: int|
                0 <= k < n ==> #[trigger] promises_all(
                    old(w).part(),
                    dev@.trace,
                    starts[k] as int,
                    starts[k + 1] as int,
                    legal(after(h0, ops@, k as nat), Some(ops@[k])),
                ),
        decreases ops@.len() - n,
    {
        let ghost t0 = dev@.trace;
        let ghost s0 = starts;
        let ghost m0 = at;
        let r = exec_op(w, dev, &ops[n]);
        proof {
            let t1 = dev@.trace;
            starts = starts.push(t1.len());
            assert forall|k: int| 0 <= k <= n implies #[trigger] m0[k] == before(old(dev)@, t1, starts[k] as int) by {
                assert(starts[k] == s0[k]);
                assert(m0[k] == before(old(dev)@, t0, s0[k] as int));
                if s0[k] > old(dev)@.trace.len() {
                    assert(t1.take(t0.len() as int)[s0[k] - 1] == t1[s0[k] - 1]);
                }
            }
            assert forall|k: int| 0 <= k <= n implies #[trigger] promises_all(
                old(w).part(),
                t1,
                starts[k] as int,
                starts[k + 1] as int,
                legal(after(h0, ops@, k as nat), Some(ops@[k])),
            ) by {
                if k < n {
                    let l = legal(after(h0, ops@, k as nat), Some(ops@[k]));
                    assert(promises_all(old(w).part(), t0, s0[k] as int, s0[k + 1] as int, l));
                    assert(s0[k + 1] <= t0.len());
                    assert forall|t: int| starts[k] <= t < starts[k + 1] implies promises(old(w).part().of(#[trigger] t1[t]), l) by {
                        assert(t1.take(t0.len() as int)[t] == t1[t]);
                        assert(promises(old(w).part().of(t0[t]), l));
                    }
                }
            }
        }
        if r.is_err() {
            proof {
                if !dev@.dead {
                    lemma_idle(w, dev@);
                }
            }
            return (n, Ghost(starts), Ghost(at));
        }
        proof {
            lemma_idle(w, dev@);
            at = at.push(dev@.media);
        }
        n += 1;
    }
    proof {
        starts = starts.push(dev@.trace.len());
        lemma_idle(w, dev@);
        assert forall|k: int| 0 <= k <= n && k < ops@.len() implies #[trigger] promises_all(
            old(w).part(),
            dev@.trace,
            starts[k] as int,
            starts[k + 1] as int,
            legal(after(h0, ops@, k as nat), Some(ops@[k])),
        ) by {}
    }
    (n, Ghost(starts), Ghost(at))
}

/// Between operations.
pub proof fn lemma_idle(w: &Journal, d: DiskState)
    requires
        w.inv(d),
        w.settled(),
        !d.dead,
    ensures
        promises(w.part().on(d), legal(hist_of(w@), None)),
{
    w.lemma_part(d);
    w.lemma_quiet(d);
    let h = hist_of(w@);
    assert(h.appended.take(w@.synced.len() as int) =~= w@.synced);
}

/// Recovery after a crash in state `m`, from which `l` was promised: what it returns is what `l` allows, it fails only if the
/// device does, and a crash during it or after it finds the promise still kept, so it can be started again any number of times.
pub fn recover<D: Disk>(part: Part, dev: &mut D, Ghost(m): Ghost<Media>, Ghost(l): Ghost<spec_fn(Records) -> bool>) -> (r: Result<
    (Journal, Vec<Vec<u8>>),
    WalError,
>)
    requires
        m.crashes_to(old(dev)@.media),
        promises(part.of(m), l),
        part.ready(old(dev)@),
        even(part),
    ensures
        r matches Ok((w, recs)) ==> {
            &&& w.inv(final(dev)@)
            &&& !final(dev)@.dead
            &&& w.sure()
            &&& w.part() == part
            &&& w@.synced == recs_of(recs)
            &&& w@.buffered.len() == 0
            &&& l(w@.synced)
            &&& promises(part.on(final(dev)@), l)
        },
        r is Err ==> old(dev)@.faulty,
        promises_all(part, final(dev)@.trace, old(dev)@.trace.len() as int, final(dev)@.trace.len() as int, l),
{
    hide(journal_good);
    hide(journal_reads);
    let ghost d0 = dev@;
    let ghost (m1, m2) = (part.of(m), part.on(d0));
    let ghost p = journal_reopens(m2);
    proof {
        part.lemma_wf(d0);
        assert forall|b: int, i: int| 0 <= b < m1.may.len() && 0 <= i < BLOCK implies (#[trigger] m2.may[b][i]).subset_of(m1.may[b][i]) by {
            assert(d0.media.may[part.lo + b][i].subset_of(m.may[part.lo + b][i]));
        }
        assert(m1.crashes_to(m2));
        assert forall|img: Image| #[trigger] m2.crash_image(img) implies m1.crash_image(img) by {
            lemma_crash_again(m1, m2, img);
        }
        lemma_kept(m2, l);
    }
    let r = Journal::open(part, dev);
    proof {
        lemma_promises(part, d0, dev@, p, l);
        if r is Ok {
            let rs = r->Ok_0.0@.synced;
            assert(journal_could(m2, rs));
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies journal_good(img) && forall|r: Records| #[trigger]
                journal_reads(img, r) ==> l(r) by {
                assert(p(img));
            }
        }
    }
    r
}

/// What was promised of all that can be read is promised of what recovery leaves.
proof fn lemma_kept(m: Media, l: spec_fn(Records) -> bool)
    requires
        promises(m, l),
    ensures
        journal_sure(m),
        forall|r: Records| #[trigger] journal_could(m, r) ==> l(r),
        forall|img: Image| #[trigger]
            journal_reopens(m)(img) ==> journal_good(img) && forall|r: Records| #[trigger] journal_reads(img, r) ==> l(r),
{
    hide(journal_good);
    hide(journal_reads);
    assert forall|r: Records| #[trigger] journal_could(m, r) implies l(r) by {
        let base = choose|base: Image| #[trigger] m.crash_image(base) && journal_reads(base, r);
    }
}

/// The first turn after recovery, from where `l` is promised: a crash meanwhile finds what `l` allows, or the new records; from then on
/// they are what is there, and `run` can go on.
pub fn resume<D: Disk>(w: &mut Journal, dev: &mut D, recs: &Vec<Vec<u8>>, Ghost(l): Ghost<spec_fn(Records) -> bool>) -> (r: Result<
    (),
    WalError,
>)
    requires
        old(w).inv(old(dev)@),
        old(w).sure(),
        !old(dev)@.dead,
        promises(old(w).part().on(old(dev)@), l),
        recs@.len() > 0,
        recs@[0]@.len() >= 4,
        gen_rec(recs_of(*recs)) == crate::journal::next(old(w).gen()),
        old(w).takes(recs_of(*recs)),
    ensures
        final(w).inv(final(dev)@),
        final(w).part() == old(w).part(),
        r is Ok ==> !final(dev)@.dead && final(w).settled() && hist_of(final(w)@) == (Hist {
            appended: recs_of(*recs),
            acked: recs@.len(),
        }),
        r is Err ==> old(dev)@.faulty,
        promises_all(
            old(w).part(),
            final(dev)@.trace,
            old(dev)@.trace.len() as int,
            final(dev)@.trace.len() as int,
            |q: Records| l(q) || q == recs_of(*recs),
        ),
{
    hide(journal_good);
    hide(journal_reads);
    let ghost d0 = dev@;
    let ghost part = w.part();
    let ghost m = part.on(d0);
    proof {
        w.lemma_part(d0);
        lemma_kept(m, l);
    }
    let r = w.turn(dev, recs);
    proof {
        lemma_promises(part, d0, dev@, journal_turns(m, recs_of(*recs)), |q: Records| l(q) || q == recs_of(*recs));
        if r is Ok {
            assert(w@.synced + w@.buffered =~= recs_of(*recs));
        }
    }
    r
}

} // verus!
