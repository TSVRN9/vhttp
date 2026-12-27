//! A stream that is over leaves (RFC 9000 §4.6: its credit goes back only then). A stream `lingers` when nothing keeps its entry any more:
//! released, both parts at their end, all its events taken, out of the delivery queue. No step leaves one that was not there before
//! (`tidy_kept`, in `peer_limits_kept`): each that can bring a part to its end, take an event or release a stream ends in `gc`.
use super::*;

verus! {

/// `gc` removes `e`.
pub(super) open(super) spec fn done(e: Entry) -> bool {
    &&& !e.queued && (e.released || e.id % 4 == 3)
    &&& e.recv matches Some(r) ==> terminal(r.rfc().state) && recv_queued(r.rfc()).len() == 0 && !r.rfc().stop_ev
    &&& e.send matches Some(p) ==> p.state() is DataRecvd || p.state() is ResetRecvd
}

impl Streams {
    /// Stream `x` has an entry that nothing keeps.
    #[verifier::opaque]
    pub closed spec fn lingers(&self, x: u64) -> bool {
        exists|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == x && done(self.entries@[k])
    }
}

/// None does.
#[verifier::opaque]
pub open spec fn tidy(s: Streams) -> bool {
    forall|x: u64| !#[trigger] s.lingers(x)
}

/// Whatever lingers in `s1` did in `s0`, but `but`.
#[verifier::opaque]
pub open spec fn tidy_but(s0: Streams, s1: Streams, but: Option<u64>) -> bool {
    forall|x: u64| #[trigger] s1.lingers(x) ==> s0.lingers(x) || but == Some(x)
}

pub open spec fn tidy_kept(s0: Streams, s1: Streams) -> bool {
    tidy_but(s0, s1, None)
}

pub proof fn lemma_tidy_on(s0: Streams, s1: Streams)
    requires
        tidy(s0),
        tidy_kept(s0, s1),
    ensures
        tidy(s1),
{
    reveal(tidy);
    reveal(tidy_but);
}

pub proof fn lemma_tidy_refl(s: Streams)
    ensures
        tidy_kept(s, s),
{
    reveal(tidy_but);
}

pub proof fn lemma_tidy_trans(s0: Streams, s1: Streams, s2: Streams)
    requires
        tidy_kept(s0, s1),
        tidy_kept(s1, s2),
    ensures
        tidy_kept(s0, s2),
{
    reveal(tidy_but);
}

pub proof fn lemma_tidy_after(s0: Streams, s1: Streams, s2: Streams)
    ensures
        tidy_kept(s0, s1) && tidy_kept(s1, s2) ==> tidy_kept(s0, s2),
{
    reveal(tidy_but);
}

pub(super) proof fn lemma_tidy_weak(s0: Streams, s1: Streams, id: u64)
    requires
        s0 == s1,
    ensures
        tidy_but(s0, s1, Some(id)),
{
    reveal(tidy_but);
}

/// A step on stream `id`, then `gc` of it.
pub(super) proof fn lemma_tidy_gc(s0: Streams, s1: Streams, s2: Streams, id: u64)
    requires
        tidy_but(s0, s1, Some(id)),
        tidy_kept(s1, s2),
        !s2.lingers(id),
    ensures
        tidy_kept(s0, s2),
{
    reveal(tidy_but);
}

/// The entries as they were.
pub(super) proof fn lemma_tidy_same(s0: Streams, s1: Streams)
    requires
        s1.entries@ == s0.entries@,
    ensures
        tidy_kept(s0, s1),
{
    reveal(tidy_but);
    reveal(Streams::lingers);
}

/// Entry `i` replaced.
pub(super) proof fn lemma_tidy_update(s0: Streams, s1: Streams, i: int, ne: Entry)
    requires
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.update(i, ne),
        ne.id == s0.entries@[i].id,
    ensures
        tidy_but(s0, s1, Some(ne.id)),
        done(ne) ==> done(s0.entries@[i]) ==> tidy_kept(s0, s1),
        !done(ne) ==> tidy_kept(s0, s1),
{
    reveal(tidy_but);
    reveal(Streams::lingers);
    let (a, t) = (s0.entries@, s1.entries@);
    assert forall|x: u64| #[trigger] s1.lingers(x) implies s0.lingers(x) || x == ne.id && done(ne) && !done(a[i]) by {
        let k = choose|k: int| 0 <= k < t.len() && (#[trigger] t[k]).id == x && done(t[k]);
        if k != i {
            assert(a[k] == t[k]);
        } else {
            assert(a[i].id == x);
        }
    }
}

/// An entry opened, which nothing lets go of yet.
pub(super) proof fn lemma_tidy_insert(s0: Streams, s1: Streams, r: int, e: Entry)
    requires
        0 <= r <= s0.entries@.len(),
        s1.entries@ == s0.entries@.insert(r, e),
        !done(e),
    ensures
        tidy_kept(s0, s1),
{
    reveal(tidy_but);
    reveal(Streams::lingers);
    let (a, t) = (s0.entries@, s1.entries@);
    assert forall|x: u64| #[trigger] s1.lingers(x) implies s0.lingers(x) by {
        let k = choose|k: int| 0 <= k < t.len() && (#[trigger] t[k]).id == x && done(t[k]);
        let kk = if k < r { k } else { k - 1 };
        assert(a[kk] == t[k]);
    }
}

/// `gc` of entry `i`: gone, or something keeps it.
pub(super) proof fn lemma_tidy_swept(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@ && !done(s0.entries@[i]) || s1.entries@ == s0.entries@.remove(i),
    ensures
        tidy_kept(s0, s1),
        !s1.lingers(s0.entries@[i].id),
{
    reveal(tidy_but);
    reveal(Streams::lingers);
    reveal(wf_entries);
    reveal(queue_ok);
    let (a, t) = (s0.entries@, s1.entries@);
    let id = a[i].id;
    assert(ids_distinct(a));
    assert forall|x: u64| #[trigger] s1.lingers(x) implies s0.lingers(x) && x != id by {
        let k = choose|k: int| 0 <= k < t.len() && (#[trigger] t[k]).id == x && done(t[k]);
        let kk = if t == a || k < i { k } else { k + 1 };
        assert(a[kk] == t[k]);
        assert(kk != i);
    }
}

pub(super) proof fn lemma_tidy_none(s: Streams)
    requires
        s.entries@.len() == 0,
    ensures
        tidy(s),
{
    reveal(tidy);
    reveal(Streams::lingers);
}

proof fn lemma_none_queued(a: Seq<Entry>, k: int)
    requires
        0 <= k < a.len(),
        a[k].queued,
    ensures
        qcount(a) > 0,
    decreases a.len(),
{
    let b = a.drop_last();
    if k < b.len() {
        assert(b[k] == a[k]);
        lemma_none_queued(b, k);
    }
}

/// With nothing in the delivery queue, a request stream that is released, and whose parts are at their end, is gone.
#[verifier::spinoff_prover]
pub proof fn lemma_over_gone(s: Streams, x: u64)
    requires
        s.wf(),
        tidy(s),
        !s.stream_backlog_spec(),
        s.is_released(x),
        x % 4 == 0,
        terminal(s.rx_spec(x).state),
        recv_queued(s.rx_spec(x)).len() == 0,
        !s.rx_spec(x).stop_ev,
        s.tx_part(x) matches Some(p) ==> p.state() is DataRecvd || p.state() is ResetRecvd,
    ensures
        s.is_removed(x),
{
    if !s.is_removed(x) {
        reveal(wf_rel);
        reveal(wf_entries);
        reveal(tidy);
        reveal(Streams::lingers);
        let a = s.entries@;
        assert(s.released@.contains(x));
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x && a[k].released;
        lemma_part_at(s, k);
        lemma_queue_ok(a, s.q);
        lemma_qinv_facts(a, s.q@);
        if a[k].queued {
            lemma_none_queued(a, k);
        }
        assert(entry_ok(a[k], s.rx_bidi, s.rx_uni));
        assert(a[k].recv->0.rfc() == s.rx_spec(x));
        assert(done(a[k]));
        assert(s.lingers(x));
    }
}

} // verus!
