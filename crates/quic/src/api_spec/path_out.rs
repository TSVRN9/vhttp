//! A PATH_CHALLENGE that waits for its answer, over a path's history (`api_spec::path_run`; RFC 9000 §8.2.3, §8.2.4): it waits until the
//! answer, the timer, or a validation begun anew (`path_heard::restarts`), and a path once validated stays so.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::path_heard::{restarts, tr_grew};
use super::path_run::*;
use crate::amp::AmpEv;

verus! {

/// The challenge `c` waits for its answer after the events `t`.
pub open spec fn out_after(t: Seq<AmpEv>, c: ([u8; 8], u64, bool)) -> bool {
    val_run(t).challenge == Some(c) && !val_run(t).owed
}

/// A path with the history `t` is validated, and carried 1200 bytes.
pub open spec fn full_tr(t: Seq<AmpEv>) -> bool {
    val_run(t).state is Validated && val_run(t).mtu_ok
}

/// Event `e` ends the wait for the answer to `d`: the answer, or the timer.
pub open spec fn ends_out(e: AmpEv, d: [u8; 8]) -> bool {
    e == AmpEv::Answered(d) || e is Expired
}

/// What was out after `t` is out after `u`, if none of the events since ended the wait and no validation began anew.
pub proof fn lemma_out_kept(t: Seq<AmpEv>, u: Seq<AmpEv>, c: ([u8; 8], u64, bool))
    requires
        tr_grew(t, u),
        run_may(u),
        out_after(t, c),
        forall|n: int| t.len() <= n < u.len() ==> !ends_out(#[trigger] u[n], c.0) && !restarts(u, n),
    ensures
        out_after(u, c),
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let v = u.drop_last();
        let n = u.len() - 1;
        assert forall|k: int| t.len() <= k < v.len() implies !ends_out(#[trigger] v[k], c.0) && !restarts(v, k) by {
            assert(v[k] == u[k]);
            assert(v.take(k) =~= u.take(k));
            assert(!restarts(u, k));
        }
        lemma_out_kept(t, v, c);
        assert(u.take(n) =~= v);
        assert(!ends_out(u[n], c.0) && !restarts(u, n));
        assert(val_may(val_run(v), u[n]));
    }
}

/// A validated path stays one, and one that carried 1200 bytes keeps that.
pub proof fn lemma_proved_kept(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
    ensures
        val_run(t).state is Validated ==> val_run(u).state is Validated,
        val_run(t).mtu_ok ==> val_run(u).mtu_ok,
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        lemma_proved_kept(t, u.drop_last());
    }
}

/// The answer validates the path, and says that it carries 1200 bytes if the challenge went in as many.
pub proof fn lemma_answer_proves(t: Seq<AmpEv>, n: int)
    requires
        run_may(t),
        0 <= n < t.len(),
        t[n] is Answered || t[n] is Validated,
    ensures
        val_run(t).state is Validated,
        t[n] is Validated || (val_run(t.take(n)).challenge->0).2 ==> val_run(t).mtu_ok,
{
    let u = t.take(n + 1);
    assert(u.drop_last() =~= t.take(n));
    lemma_proved_kept(u, t);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
//# If an endpoint sends a PATH_CHALLENGE frame in a datagram that is not
//# expanded to at least 1200 bytes and if the response to it validates
//# the peer address, the path is validated but not the path MTU.
/// A path that carried 1200 bytes was validated by the handshake, or answered a challenge in as many.
pub proof fn lemma_full_from(t: Seq<AmpEv>) -> (n: int)
    requires
        run_may(t),
        val_run(t).mtu_ok,
    ensures
        0 <= n < t.len(),
        t[n] is Validated || t[n] is Answered && (val_run(t.take(n)).challenge matches Some(c) && c.2 && t[n] == AmpEv::Answered(c.0)),
    decreases t.len(),
{
    let v = t.drop_last();
    if val_run(v).mtu_ok {
        let n = lemma_full_from(v);
        assert(v.take(n) =~= t.take(n));
        assert(t[n] == v[n]);
        n
    } else {
        assert(t.take(t.len() - 1) =~= v);
        assert(val_may(val_run(v), t.last()));
        t.len() - 1
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// A path found too small was validated when the timer gave up a challenge there, and none has shown before that it carries 1200 bytes.
pub proof fn lemma_small_from(t: Seq<AmpEv>) -> (n: int)
    requires
        run_may(t),
        val_run(t).mtu_failed,
    ensures
        0 <= n < t.len(),
        t[n] is Expired,
        val_run(t.take(n)).state is Validated && !val_run(t.take(n)).mtu_ok,
        val_run(t.take(n)).challenge is Some && !val_run(t.take(n)).owed,
        forall|k: int| n < k < t.len() ==> !((#[trigger] t[k]) is Answered) && !(t[k] is Validated),
    decreases t.len(),
{
    let v = t.drop_last();
    assert(t.take(t.len() - 1) =~= v);
    if val_run(v).mtu_failed {
        let n = lemma_small_from(v);
        assert(v.take(n) =~= t.take(n));
        assert(t[n] == v[n]);
        assert forall|k: int| n < k < t.len() implies !((#[trigger] t[k]) is Answered) && !(t[k] is Validated) by {
            if k < v.len() {
                assert(t[k] == v[k]);
            }
        }
        n
    } else {
        assert(val_may(val_run(v), t.last()));
        t.len() - 1
    }
}

/// A challenge that waits on a path validated without its size went in 1200 bytes.
pub proof fn lemma_sized(t: Seq<AmpEv>)
    requires
        run_may(t),
    ensures
        ({
            let v = val_run(t);
            v.state is Validated && !v.mtu_ok && !v.owed && v.challenge is Some ==> (v.challenge->0).2
        }),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_sized(t.drop_last());
    }
}

} // verus!
