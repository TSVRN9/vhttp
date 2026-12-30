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
use quic::api_spec::chals_by::{lemma_newest_taken, lemma_taken_newest};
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

/// An answer that counted in a life counts as it goes on.
pub proof fn lemma_answered_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr, full: bool)
    requires
        a.is_prefix_of(b),
        answered_in(h, a, to, full),
    ensures
        answered_in(h, b, to, full),
{
    reveal(answered_in);
    let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(h, a.take(i), to, d, full);
    assert(b[i] == a[i]);
    assert(b.take(i) =~= a.take(i));
    assert(answered_by(b[i], d));
}

/// Acts that sent nothing have no answer to count.
pub proof fn lemma_answered_unsent(h: Seq<Ev>, a: Seq<Act>, to: Addr, full: bool)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        !answered_in(h, a, to, full),
{
    reveal(answered_in);
    assert forall|i: int, d: Seq<u8>| 0 <= i < a.len() && #[trigger] answered_by(a[i], d) implies !answer_counts(h, a.take(i), to, d, full) by {
        assert forall|k: int| 0 <= k < i implies !((#[trigger] a.take(i)[k]) is Sent) by {
            assert(a.take(i)[k] == a[k]);
        }
        lemma_unsent_asks(h, a.take(i), to);
    }
}

proof fn lemma_unsent_asks(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        asks_sent_to(h, a, to).len() == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !((#[trigger] a.drop_last()[i]) is Sent) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_unsent_asks(h, a.drop_last(), to);
        assert(!(a[a.len() - 1] is Sent));
    }
}

/// An answer counts only for an address that a challenge of its data went to.
pub proof fn lemma_answered_asked(h: Seq<Ev>, a: Seq<Act>, to: Addr, full: bool) -> (d: Seq<u8>)
    requires
        answered_in(h, a, to, full),
    ensures
        crate::amps::asked_to(h, a, d, to),
{
    reveal(answered_in);
    let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(h, a.take(i), to, d, full);
    let s = asks_sent_to(h, a.take(i), to);
    let k = choose|k: int| 0 <= k < s.len() && s.len() - 1 - quic::path::MAX_PAST <= k && (#[trigger] s[k]).0 == d && (full ==> s[k].1);
    lemma_asks_frames(h, a.take(i), to, k);
    assert(a.take(i).is_prefix_of(a));
    crate::amps::lemma_more_acts(h, a.take(i), a, to);
    d
}

proof fn lemma_asks_frames(h: Seq<Ev>, a: Seq<Act>, to: Addr, k: int)
    requires
        0 <= k < asks_sent_to(h, a, to).len(),
    ensures
        crate::amps::asked_to(h, a, asks_sent_to(h, a, to)[k].0, to),
    decreases a.len(),
{
    let q = a.drop_last();
    let d = asks_sent_to(h, a, to)[k].0;
    assert(q.is_prefix_of(a));
    if k < asks_sent_to(h, q, to).len() {
        assert(asks_sent_to(h, a, to)[k] == asks_sent_to(h, q, to)[k]);
        lemma_asks_frames(h, q, to, k);
        crate::amps::lemma_more_acts(h, q, a, to);
    } else {
        let at = a.last()->Sent_at;
        let fs = frames_of(ev_now(h[at]), to, a.last()->Sent_ps);
        let j = lemma_asks_from(fs, ev_data(h[at]).len() >= 1200, k - asks_sent_to(h, q, to).len());
        lemma_frames_of_peer(ev_now(h[at]), to, a.last()->Sent_ps, j);
        assert(frames_out(h, a) =~= frames_out(h, q) + fs);
        let n = frames_out(h, q).len() + j;
        assert(frames_out(h, a)[n] == fs[j]);
    }
}

proof fn lemma_asks_from(fs: Seq<Fr>, full: bool, k: int) -> (j: int)
    requires
        0 <= k < asks_in(fs, full).len(),
    ensures
        0 <= j < fs.len(),
        fs[j].f == quic::frame::SpecFrame::PathChallenge(asks_in(fs, full)[k].0),
    decreases fs.len(),
{
    let q = fs.drop_last();
    if k < asks_in(q, full).len() {
        assert(asks_in(fs, full)[k] == asks_in(q, full)[k]);
        let j = lemma_asks_from(q, full, k);
        assert(fs[j] == q[j]);
        j
    } else {
        fs.len() - 1
    }
}

proof fn lemma_frames_of_peer(now: u64, to: Addr, ps: Seq<quic::datagram::SpecOutPacket>, j: int)
    requires
        0 <= j < frames_of(now, to, ps).len(),
    ensures
        frames_of(now, to, ps)[j].peer == to,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        if j < frames_of(now, to, q).len() {
            lemma_frames_of_peer(now, to, q, j);
        }
    }
}

/// An act that sends nothing asks nothing.
pub proof fn lemma_asks_unsent_push(h: Seq<Ev>, a: Seq<Act>, x: Act, to: Addr)
    requires
        !(x is Sent),
    ensures
        asks_sent_to(h, a.push(x), to) == asks_sent_to(h, a, to),
{
    assert(a.push(x).drop_last() =~= a);
    assert(asks_sent_to(h, a.push(x), to) =~= asks_sent_to(h, a, to));
}

/// What was validated stays so as an act that forgets no path is put at the end of a life that forgot none.
pub proof fn lemma_valid_push(h: Seq<Ev>, a: Seq<Act>, x: Act, to: Addr)
    requires
        crate::amps::no_drop(a),
        !(x is Dropped),
        validated(h, a, to),
    ensures
        validated(h, a.push(x), to),
{
    let b = a.push(x);
    assert(crate::amps::no_drop(b)) by {
        assert forall|i: int| 0 <= i < b.len() implies !((#[trigger] b[i]) is Dropped) by {
            if i < a.len() {
                assert(b[i] == a[i]);
            }
        }
    }
    crate::amps::lemma_since_all(a, to);
    crate::amps::lemma_since_all(b, to);
    assert(a.is_prefix_of(b));
    if answered_in(h, a, to, false) {
        lemma_answered_more(h, a, b, to, false);
    } else {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        assert(b[i] == a[i]);
    }
}

pub proof fn lemma_contains_push(s: Seq<quic::frame::SpecFrame>, f: quic::frame::SpecFrame)
    ensures
        forall|y: quic::frame::SpecFrame| #[trigger] s.push(f).contains(y) <==> s.contains(y) || y == f,
{
    assert forall|y: quic::frame::SpecFrame| #[trigger] s.push(f).contains(y) <==> s.contains(y) || y == f by {
        if s.push(f).contains(y) {
            let i = choose|i: int| 0 <= i < s.push(f).len() && s.push(f)[i] == y;
            if i < s.len() {
                assert(s[i] == y);
            }
        }
        if s.contains(y) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
            assert(s.push(f)[i] == y);
        }
        assert(s.push(f)[s.len() as int] == f);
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

/// No two paths of the table take the same data: two draws of eight random bytes that were equal (one in 2^64,
/// `master::asks_anew`).
pub open spec fn datas_apart(pa: Paths) -> bool {
    forall|p: PathId, r: PathId, d: [u8; 8]| p != r && pa.has(p) && pa.has(r) && #[trigger] quic::path::takes(pa.path(p), d)
        ==> !#[trigger] quic::path::takes(pa.path(r), d)
}

/// The converse of `takes_counted`: what counts for an address the acts have not validated, the path there takes.
#[verifier::opaque]
pub open spec fn counted_taken(h: Seq<Ev>, a: Seq<Act>, pa: Paths, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId, y: Seq<u8>| m.contains_key(p) && !validated(h, a, m[p]) && #[trigger] answer_counts(h, a, m[p], y, false)
        ==> exists|d: [u8; 8]| d@ == y && #[trigger] quic::path::takes(pa.path(p), d)
}

/// ... as it does at each view (`asks::asks_told`: the path's challenges are the sends to its address, in order).
pub proof fn lemma_held_takes(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId, y: Seq<u8>) -> (d: [u8; 8])
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(p),
        m.contains_key(p),
        !validated(h, a, m[p]),
        !quic::amp::validated_in(tr(q.h3s.conn.paths.paths, p)),
        answer_counts(h, a, m[p], y, false),
    ensures
        d@ == y,
        quic::path::takes(q.h3s.conn.paths.paths.path(p), d),
{
    reveal(amp_told);
    let ps = q.h3s.conn.paths.paths;
    ps.lemma_wf();
    ps.lemma_val(p);
    let x = ps.path(p);
    assert(ps.has(p) && ps.ever(p));
    assert(quic::path::path_ok(x));
    reveal(path_ran);
    let t = x.amp_trace;
    assert(tr(ps, p) == t);
    let s = asks_sent_to(h, a, m[p]);
    let k = choose|k: int| 0 <= k < s.len() && s.len() - 1 - quic::path::MAX_PAST <= k && (#[trigger] s[k]).0 == y;
    assert(crate::asks::asks_data(h, a, m[p]) == quic::api_spec::chals_by::asked_data(t)) by {
        reveal(crate::asks::asks_told);
    }
    assert(crate::asks::asks_data(h, a, m[p]).len() == s.len());
    assert(crate::asks::asks_data(h, a, m[p])[k] == s[k].0);
    lemma_newest_taken(x, k)
}

} // verus!
