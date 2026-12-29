//! RFC 9000 §8.2.4 over `master::answered_in`, which counts an answer only of the newest challenge sent to its address or of one of the
//! `quic::path::MAX_PAST` before it: what an act put at the end adds to it, and that what an unvalidated path still takes counts
//! (`takes_counted`, part of `paths_resp::frame_agree`). Row mm-rec-paths.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, addr_free};
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use quic::datagram::PathId;
use quic::path::Paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::path_ran;
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::lemma_taken_newest;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// An act put at the end adds an answer only of its own packet, to a challenge that counts after the acts before it.
pub proof fn lemma_answered_push(h: Seq<Ev>, a: Seq<Act>, x: Act, to: Addr, full: bool)
    ensures
        answered_in(h, a.push(x), to, full) <==> answered_in(h, a, to, full) || exists|d: Seq<u8>| #[trigger] answered_by(x, d) && answer_counts(h, a, to, d, full),
{
    reveal(answered_in);
    let b = a.push(x);
    assert(b.take(a.len() as int) =~= a);
    assert(b[a.len() as int] == x);
    assert forall|i: int| 0 <= i < a.len() implies b[i] == a[i] && #[trigger] b.take(i) == a.take(i) by {
        assert(b.take(i) =~= a.take(i));
    }
    if answered_in(h, b, to, full) {
        let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(b[i], d)] 0 <= i < b.len() && answered_by(b[i], d) && answer_counts(h, b.take(i), to, d, full);
        if i < a.len() {
            assert(b.take(i) == a.take(i));
            assert(answered_by(a[i], d));
        } else {
            assert(answered_by(x, d));
        }
    }
    if answered_in(h, a, to, full) {
        let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(h, a.take(i), to, d, full);
        assert(b.take(i) == a.take(i));
        assert(answered_by(b[i], d));
    }
    if exists|d: Seq<u8>| #[trigger] answered_by(x, d) && answer_counts(h, a, to, d, full) {
        let d = choose|d: Seq<u8>| #[trigger] answered_by(x, d) && answer_counts(h, a, to, d, full);
        assert(answered_by(b[a.len() as int], d));
    }
}

/// What a path of the table still takes, at an address that `a` has not validated, counts after `a`.
#[verifier::opaque]
pub open spec fn takes_counted(h: Seq<Ev>, a: Seq<Act>, pa: Paths, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId, d: [u8; 8]| m.contains_key(p) && !validated(h, a, m[p]) && #[trigger] quic::path::takes(pa.path(p), d)
        ==> answer_counts(h, a, m[p], d@, false)
}

/// ... over other acts that validate no less and sent the same challenges.
pub proof fn lemma_counted_acts(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, pa: Paths, m: Map<PathId, Addr>)
    requires
        takes_counted(h, a, pa, m),
        forall|to: Addr| validated(h, a, to) ==> #[trigger] validated(h, b, to),
        forall|to: Addr| #[trigger] asks_sent_to(h, b, to) == asks_sent_to(h, a, to),
    ensures
        takes_counted(h, b, pa, m),
{
    reveal(takes_counted);
    assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && !validated(h, b, m[p]) && #[trigger] quic::path::takes(pa.path(p), d) implies answer_counts(h, b,
        m[p], d@, false) by {
        assert(!validated(h, a, m[p]));
        assert(asks_sent_to(h, b, m[p]) == asks_sent_to(h, a, m[p]));
    }
}

/// ... and of another table whose paths take nothing new.
pub proof fn lemma_counted_table(h: Seq<Ev>, a: Seq<Act>, pa: Paths, pb: Paths, m: Map<PathId, Addr>)
    requires
        takes_counted(h, a, pa, m),
        forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pb.path(p), d) ==> quic::path::takes(pa.path(p), d),
    ensures
        takes_counted(h, a, pb, m),
{
    reveal(takes_counted);
    assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && !validated(h, a, m[p]) && #[trigger] quic::path::takes(pb.path(p), d) implies answer_counts(h, a,
        m[p], d@, false) by {
        assert(quic::path::takes(pa.path(p), d));
    }
}

/// What a path of a view takes, at an address not validated yet, counts (`asks::asks_told`: its challenges are the sends to its
/// address, in order).
pub proof fn lemma_held_counts(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId, d: [u8; 8])
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(p),
        m.contains_key(p),
        !validated(h, a, m[p]),
        quic::path::takes(q.h3s.conn.paths.paths.path(p), d),
    ensures
        answer_counts(h, a, m[p], d@, false),
{
    reveal(amp_told);
    let ps = q.h3s.conn.paths.paths;
    ps.lemma_wf();
    ps.lemma_val(p);
    let y = ps.path(p);
    assert(ps.has(p) && ps.ever(p));
    assert(quic::path::path_ok(y));
    reveal(path_ran);
    let t = y.amp_trace;
    assert(tr(ps, p) == t);
    assert(!quic::amp::validated_in(t));
    let k = lemma_taken_newest(y, d);
    let s = asks_sent_to(h, a, m[p]);
    assert(crate::asks::asks_data(h, a, m[p]) == quic::api_spec::chals_by::asked_data(t)) by {
        reveal(crate::asks::asks_told);
    }
    assert(crate::asks::asks_data(h, a, m[p]).len() == s.len());
    assert(crate::asks::asks_data(h, a, m[p])[k] == s[k].0);
}

} // verus!
