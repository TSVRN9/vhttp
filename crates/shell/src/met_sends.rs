//! `met_paths::met_told` over an act (row mm-rec-paths): an act that sends the path's address no challenge keeps it, and the
//! datagram a poll sent on the path gives the acts and the history the same challenge, or none.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::no_drop;
use crate::master::*;
use crate::met_paths::{answers_told, asked_pairs, met_told, one_an_act};
use crate::met_steps::{answers_new_told, lemma_met_step, lemma_one_push};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_met::started_free;
use crate::theorem::{Addr, Ev};
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{frame_out, path_frame, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{run_may, val_may, val_run, val_step};
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::path::SpecPath;

verus! {

/// An act that sends `x` nothing keeps it.
pub proof fn lemma_met_other(h: Seq<Ev>, a: Seq<Act>, s: Act, y: SpecPath, x: Addr)
    requires
        met_told(h, a, y, x),
        no_drop(a),
        !(s is Dropped),
        s is Sent ==> ev_peer(h[s->Sent_at]) != x,
    ensures
        met_told(h, a.push(s), y, x),
{
    let b = a.push(s);
    let t = y.amp_trace;
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    assert(b.drop_last() =~= a);
    assert(asks_sent_to(h, b, x) =~= asks_sent_to(h, a, x));
    reveal(met_told);
    lemma_one_push(h, a, s, x);
    assert(t.skip(t.len() as int) =~= Seq::<AmpEv>::empty());
    assert(asks_sent_to(h, b, x) =~= asks_sent_to(h, a, x) + asked_pairs(t.skip(t.len() as int)));
    assert(tr_grew(t, t));
    assert(started_free(t, t));
    assert(answers_new_told(h, b, t, t, x));
    lemma_no_drop_push(a, s);
    assert(val_run(t).mtu_ok ==> carried_full(h, b, x)) by {
        if val_run(t).mtu_ok {
            crate::met_units::lemma_carried_on(h, a, b, x);
        }
    }
    lemma_met_step(h, a, b, y, y, x);
}

proof fn lemma_no_drop_push(a: Seq<Act>, s: Act)
    requires
        no_drop(a),
        !(s is Dropped),
    ensures
        no_drop(a.push(s)),
{
    assert forall|n: int| 0 <= n < a.push(s).len() implies !((#[trigger] a.push(s)[n]) is Dropped) by {
        if n < a.len() {
            assert(a.push(s)[n] == a[n]);
        }
    }
}

/// The datagram of the send `s` to `x`, of `n` bytes, and what its path's history gained by the poll that wrote it, going
/// from `t` to `t2`: the PATH frames `fs` of the datagram, and then the bytes (`path_heard::paths_sent`).
pub open spec fn polled(h: Seq<Ev>, s: Act, t: Seq<AmpEv>, t2: Seq<AmpEv>, x: Addr, fs: Seq<SpecFrame>, n: nat, now: u64) -> bool {
    &&& s is Sent && ev_peer(h[s->Sent_at]) == x && ev_data(h[s->Sent_at]).len() == n && n <= MIN_INITIAL_DATAGRAM
    &&& tr_grew(t, t2)
    &&& t2.len() == t.len() + fs.len() + 1
    &&& t2.last() == AmpEv::Sent(n)
    &&& forall|i: int| 0 <= i < fs.len() ==> frame_out(#[trigger] t2[t.len() + i], fs[i], now, n)
    &&& fs.len() > 0 ==> s->Sent_ps.len() == 1 && s->Sent_ps[0].frames == fs
    &&& fs.len() == 0 ==> forall|i: int, j: int|
        0 <= i < s->Sent_ps.len() && 0 <= j < s->Sent_ps[i].frames.len() ==> !path_frame(#[trigger] s->Sent_ps[i].frames[j])
}

/// The send on the path keeps it.
pub proof fn lemma_met_sent(h: Seq<Ev>, a: Seq<Act>, s: Act, y: SpecPath, y2: SpecPath, x: Addr, fs: Seq<SpecFrame>, n: nat, now: u64)
    requires
        met_told(h, a, y, x),
        no_drop(a),
        polled(h, s, y.amp_trace, y2.amp_trace, x, fs, n, now),
        run_may(y2.amp_trace),
    ensures
        met_told(h, a.push(s), y2, x),
{
    let b = a.push(s);
    let (t, t2) = (y.amp_trace, y2.amp_trace);
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    assert(b.drop_last() =~= a);
    lemma_no_drop_push(a, s);
    lemma_new_sends(h, s, t, t2, x, fs, n, now);
    let ps = s->Sent_ps;
    let own = asks_in(frames_of(ev_now(h[s->Sent_at]), x, ps), ev_data(h[s->Sent_at]).len() >= MIN_INITIAL_DATAGRAM);
    assert(asks_sent_to(h, b, x) == asks_sent_to(h, a, x) + own);
    lemma_quiet_events(t, t2, x, fs, n, now);
    lemma_one_asked(t, t2);
    assert(val_run(t2).mtu_ok == val_run(t).mtu_ok) by {
        lemma_mtu_kept(t, t2, t2.len() as int);
        assert(t2.take(t2.len() as int) =~= t2);
    }
    reveal(met_told);
    crate::met_steps::lemma_asked_split(t, t2);
    lemma_one_push(h, a, s, x);
    assert(val_run(t2).mtu_ok ==> carried_full(h, b, x)) by {
        if val_run(t2).mtu_ok {
            crate::met_units::lemma_carried_on(h, a, b, x);
        }
    }
    lemma_met_step(h, a, b, y, y2, x);
}

/// The events of a poll send, echo or ask.
proof fn lemma_quiet_events(t: Seq<AmpEv>, t2: Seq<AmpEv>, x: Addr, fs: Seq<SpecFrame>, n: nat, now: u64)
    requires
        tr_grew(t, t2),
        t2.len() == t.len() + fs.len() + 1,
        t2.last() == AmpEv::Sent(n),
        forall|i: int| 0 <= i < fs.len() ==> frame_out(#[trigger] t2[t.len() + i], fs[i], now, n),
    ensures
        forall|e: int| t.len() <= e < t2.len() ==> (#[trigger] t2[e]) is Sent || t2[e] is Echoed || t2[e] is Asked,
        started_free(t, t2),
{
    assert forall|e: int| t.len() <= e < t2.len() implies (#[trigger] t2[e]) is Sent || t2[e] is Echoed || t2[e] is Asked by {
        if e < t2.len() - 1 {
            assert(frame_out(t2[t.len() + (e - t.len())], fs[e - t.len()], now, n));
        }
    }
}

/// The challenges the datagram holds are those the history gained.
proof fn lemma_new_sends(h: Seq<Ev>, s: Act, t: Seq<AmpEv>, t2: Seq<AmpEv>, x: Addr, fs: Seq<SpecFrame>, n: nat, now: u64)
    requires
        polled(h, s, t, t2, x, fs, n, now),
    ensures
        asks_in(frames_of(ev_now(h[s->Sent_at]), x, s->Sent_ps), ev_data(h[s->Sent_at]).len() >= MIN_INITIAL_DATAGRAM)
            == asked_pairs(t2.skip(t.len() as int)),
{
    let ps = s->Sent_ps;
    let full = ev_data(h[s->Sent_at]).len() >= MIN_INITIAL_DATAGRAM;
    let at = ev_now(h[s->Sent_at]);
    let new = t2.skip(t.len() as int);
    assert(new.len() == fs.len() + 1);
    assert(new.drop_last() =~= new.take(fs.len() as int));
    assert(new.last() == AmpEv::Sent(n));
    assert(asked_pairs(new) =~= asked_pairs(new.take(fs.len() as int)));
    if fs.len() > 0 {
        let p = ps[0];
        let fr = frs(p.kind, p.pn, at, x, p.frames);
        assert(ps.drop_last() =~= Seq::<SpecOutPacket>::empty());
        assert(frames_of(at, x, ps.drop_last()) =~= Seq::<Fr>::empty());
        assert(frames_of(at, x, ps) =~= fr);
        assert forall|i: int| 0 <= i < fs.len() implies frame_out(#[trigger] new[i], fs[i], now, n) by {
            assert(new[i] == t2[t.len() + i]);
        }
        assert forall|i: int| 0 <= i < fs.len() implies (#[trigger] fr[i]).f == fs[i] by {
            assert(p.frames == fs);
        }
        lemma_same_asks(new, fr, fs, n, now, full, fs.len() as int);
        assert(fr.take(fs.len() as int) =~= fr);
    } else {
        assert(new.take(0) =~= Seq::<AmpEv>::empty());
        let own = asks_in(frames_of(at, x, ps), full);
        if own.len() > 0 {
            let j = crate::met_paths::lemma_asked_packet(at, x, ps, full, 0);
            let k = choose|k: int| 0 <= k < ps[j].frames.len() && ps[j].frames[k] == SpecFrame::PathChallenge(own[0].0);
            assert(path_frame(ps[j].frames[k]));
        }
        assert(own =~= Seq::<(Seq<u8>, bool)>::empty());
    }
}

proof fn lemma_same_asks(new: Seq<AmpEv>, fr: Seq<Fr>, fs: Seq<SpecFrame>, n: nat, now: u64, full: bool, k: int)
    requires
        0 <= k <= fs.len(),
        new.len() == fs.len() + 1,
        fr.len() == fs.len(),
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fr[i]).f == fs[i],
        forall|i: int| 0 <= i < fs.len() ==> frame_out(#[trigger] new[i], fs[i], now, n),
        n <= MIN_INITIAL_DATAGRAM,
        full == (n >= MIN_INITIAL_DATAGRAM),
    ensures
        asked_pairs(new.take(k)) == asks_in(fr.take(k), full),
    decreases k,
{
    if k == 0 {
        assert(new.take(0) =~= Seq::<AmpEv>::empty());
        assert(fr.take(0) =~= Seq::<Fr>::empty());
    } else {
        lemma_same_asks(new, fr, fs, n, now, full, k - 1);
        let (u, v) = (new.take(k), fr.take(k));
        assert(u.drop_last() =~= new.take(k - 1));
        assert(u.last() == new[k - 1]);
        assert(v.drop_last() =~= fr.take(k - 1));
        assert(v.last() == fr[k - 1]);
        assert(frame_out(new[k - 1], fs[k - 1], now, n));
        assert(asked_pairs(u) =~= asks_in(v, full));
    }
}

/// With no validation started between them, a history gains one challenge at most (RFC 9000 §8.2.1).
pub(crate) proof fn lemma_one_asked(t: Seq<AmpEv>, t2: Seq<AmpEv>)
    requires
        tr_grew(t, t2),
        run_may(t2),
        forall|e: int| t.len() <= e < t2.len() ==> !((#[trigger] t2[e]) is Started),
    ensures
        asked_pairs(t2).len() <= asked_pairs(t).len() + 1,
{
    lemma_one_asked_upto(t, t2, t2.len() as int);
    assert(t2.take(t2.len() as int) =~= t2);
}

proof fn lemma_one_asked_upto(t: Seq<AmpEv>, t2: Seq<AmpEv>, e: int)
    requires
        tr_grew(t, t2),
        run_may(t2),
        forall|i: int| t.len() <= i < t2.len() ==> !((#[trigger] t2[i]) is Started),
        t.len() <= e <= t2.len(),
    ensures
        asked_pairs(t2.take(e)).len() <= asked_pairs(t).len() + 1,
        asked_pairs(t2.take(e)).len() == asked_pairs(t).len() + 1 ==> !val_run(t2.take(e)).owed,
    decreases e,
{
    if e == t.len() {
        assert(t2.take(e) =~= t);
    } else {
        lemma_one_asked_upto(t, t2, e - 1);
        let (u, d) = (t2.take(e), t2.take(e - 1));
        assert(u.drop_last() =~= d);
        assert(u.last() == t2[e - 1]);
        assert(val_run(u) == val_step(val_run(d), t2[e - 1]));
        quic::api_spec::path_run::lemma_may_before(u, t2);
        assert(val_may(val_run(d), t2[e - 1]));
        assert(!(t2[e - 1] is Started));
        assert(asked_pairs(u) =~= asked_pairs(d) + match t2[e - 1] {
            AmpEv::Asked { data, padded, .. } => seq![(data@, padded)],
            _ => Seq::empty(),
        });
    }
}

/// A poll's events leave what the path was found to carry.
proof fn lemma_mtu_kept(t: Seq<AmpEv>, t2: Seq<AmpEv>, e: int)
    requires
        tr_grew(t, t2),
        forall|i: int| t.len() <= i < t2.len() ==> (#[trigger] t2[i]) is Sent || t2[i] is Echoed || t2[i] is Asked,
        t.len() <= e <= t2.len(),
    ensures
        val_run(t2.take(e)).mtu_ok == val_run(t).mtu_ok,
    decreases e,
{
    if e == t.len() {
        assert(t2.take(e) =~= t);
    } else {
        lemma_mtu_kept(t, t2, e - 1);
        let (u, d) = (t2.take(e), t2.take(e - 1));
        assert(u.drop_last() =~= d);
        assert(u.last() == t2[e - 1]);
        assert(val_run(u) == val_step(val_run(d), t2[e - 1]));
    }
}

} // verus!
