//! The call that ended an open connection and took several packets, the first of them `k`, those after it with no ACK frame and no
//! PATH_RESPONSE (`lemma_lead_heard`): loss recovery did all of the first packet's frames and nothing that a later frame decides, so the
//! closing or draining period that began there (RFC 9000 §10.2) has the round trip that the first packet left (RFC 9002 §5).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::cuts::*;
use super::heard_one::{lemma_kept_receive, tp_kept};
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use super::unheard::{lemma_call_led, lemma_deaf_ran};
use crate::shut::call_at;
use quic::api_spec::conn_step::*;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_run::{clamped, ld_ok, LdRun};
use quic::conn::conn_ld_ok;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::h3s_event::AppEvent;
use crate::glue::TlsCall;

verus! {

/// No frame of the packet is one that loss recovery acts on (RFC 9002 A.7; RFC 9000 §9.4).
pub open spec fn deaf_frames(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]) is Ack) && !(fs[i] is PathResponse)
}

/// The packets that the entries of `b` after the `k`th took are so.
pub open spec fn deaf_after(b: Seq<TlsCall>, k: int) -> bool {
    forall|v: int| k < v < b.len() && (#[trigger] b[v]) is Got ==> deaf_frames(b[v]->Got_p.frames)
}

proof fn lemma_frames_deaf(o: LdRun, n: LdRun, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: quic::api::recovery::AckTp)
    requires
        ld_frames(o, n, of_kind(k, fs), now, tp),
        deaf_frames(fs),
    ensures
        ld_idle(o, n),
    decreases fs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    let xs = of_kind(k, fs);
    if fs.len() > 0 {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        assert(xs.drop_last() =~= of_kind(k, fs.drop_last()));
        assert(deaf_frames(fs.drop_last())) by {
            assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]) is Ack) && !(fs.drop_last()[i] is PathResponse) by {
                assert(fs.drop_last()[i] == fs[i]);
            }
        }
        assert(!(fs[fs.len() - 1] is Ack) && !(fs[fs.len() - 1] is PathResponse));
        lemma_frames_deaf(o, a, k, fs.drop_last(), now, tp);
        lemma_idle_cat(o, b, n);
    }
}

/// The steps around the `k`th entry's, the only one that a frame decides.
proof fn lemma_around(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64) -> (r: (LdRun, LdRun))
    requires
        log_ran(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got,
        forall|v: int| i <= v < k ==> !((#[trigger] b[v]) is Got),
        deaf_after(b, k),
    ensures
        ld_idle(o, r.0),
        entry_ran(r.0, r.1, b.take(k), b[k], now),
        ld_idle(r.1, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    let c = b.drop_last();
    let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
    if k == b.len() - 1 {
        assert forall|v: int| i <= v < c.len() implies !((#[trigger] c[v]) is Got) by {
            assert(c[v] == b[v]);
        }
        lemma_deaf_ran(o, m, c, i, now);
        assert(b.take(k) =~= c);
        lemma_idle_refl(n);
        (m, n)
    } else {
        assert(c[k] == b[k]);
        assert forall|v: int| i <= v < k implies !((#[trigger] c[v]) is Got) by {
            assert(c[v] == b[v]);
        }
        assert(deaf_after(c, k)) by {
            assert forall|v: int| k < v < c.len() && (#[trigger] c[v]) is Got implies deaf_frames(c[v]->Got_p.frames) by {
                assert(c[v] == b[v]);
            }
        }
        let r = lemma_around(o, m, c, i, k, now);
        assert(c.take(k) =~= b.take(k));
        if b.last() is Got {
            assert(b[b.len() - 1] == b.last());
            lemma_frames_deaf(m, n, b.last()->Got_p.kind, b.last()->Got_p.frames, now, quictls_tp(c, b.last()->Got_seen));
        }
        lemma_idle_cat(r.1, m, n);
        r
    }
}

/// What the client's parameters were when the datagram of an entry after `b` was taken up, `seen` entries in.
pub open spec fn quictls_tp(b: Seq<TlsCall>, seen: nat) -> quic::api::recovery::AckTp {
    crate::api_spec::qs_ran::ack_tp_in(b.take(seen as int))
}

/// ... of a history that a call cut.
proof fn lemma_around_cut(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, k2: int, now: u64) -> (r: (LdRun, LdRun))
    requires
        log_cut(o, n, b, i, now),
        i <= k < k2 < b.len(),
        b[k] is Got,
        b[k2] is Got,
        forall|v: int| i <= v < k ==> !((#[trigger] b[v]) is Got),
        deaf_after(b, k),
    ensures
        ld_idle(o, r.0),
        entry_ran(r.0, r.1, b.take(k), b[k], now),
        ld_idle(r.1, n),
{
    assert(exists|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m)) by {
        reveal(log_cut);
    }
    let (j, m) = choose|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m);
    assert(k2 <= j) by {
        if j < k2 {
            assert(!(b[k2] is Got));
        }
    }
    let c = b.take(j);
    assert(c[k] == b[k]);
    assert forall|v: int| i <= v < k implies !((#[trigger] c[v]) is Got) by {
        assert(c[v] == b[v]);
    }
    assert(deaf_after(c, k)) by {
        assert forall|v: int| k < v < c.len() && (#[trigger] c[v]) is Got implies deaf_frames(c[v]->Got_p.frames) by {
            assert(c[v] == b[v]);
        }
    }
    let r = lemma_around(o, m, c, i, k, now);
    assert(c.take(k) =~= b.take(k));
    assert(ld_idle(m, n)) by {
        if j < b.len() {
            let p = b[j]->Got_p;
            let xs = of_kind(p.kind, p.frames);
            let tp = quictls_tp(c, b[j]->Got_seen);
            assert(exists|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, tp)) by {
                reveal(ld_upto);
            }
            let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, tp);
            assert(xs.take(f) =~= of_kind(p.kind, p.frames.take(f)));
            assert(deaf_frames(p.frames.take(f))) by {
                assert(deaf_frames(p.frames));
                assert forall|v: int| 0 <= v < f implies !((#[trigger] p.frames.take(f)[v]) is Ack) && !(p.frames.take(f)[v] is PathResponse) by {
                    assert(p.frames.take(f)[v] == p.frames[v]);
                }
            }
            lemma_frames_deaf(m, n, p.kind, p.frames.take(f), now, tp);
        }
    }
    lemma_idle_cat(r.1, m, n);
    r
}

/// The steps of the call that took those packets and ended the connection: all of the first packet's frames, to `z`, and none that a frame
/// decides after. TLS was not called, so the client's transport parameters are as they were.
pub proof fn lemma_lead_heard(old: SpecQuicServer, d: Seq<u8>, path: PathId, t: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, k: int, k2: int) -> (z: LdRun)
    requires
        receive_step(old, d, path, t, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        crate::api_spec::tls_broke::unfed(old.log, new.log),
        old.log.len() <= k < k2 < new.log.len(),
        new.log[k] is Got,
        new.log[k2] is Got,
        forall|v: int| old.log.len() <= v < k ==> !((#[trigger] new.log[v]) is Got),
        deaf_after(new.log, k),
    ensures
        ld_frames(old.h3s.conn.ld, z, of_kind(new.log[k]->Got_p.kind, new.log[k]->Got_p.frames), clamped(t, old.h3s.conn.now),
            quictls_tp(new.log.take(k), new.log[k]->Got_seen)),
        ld_idle(z, new.h3s.conn.ld),
        new.h3s.conn.hs.peer_tp == old.h3s.conn.hs.peer_tp,
        conn_ld_ok(old.h3s.conn) && conn_ld_ok(new.h3s.conn),
        crate::api_spec::qs_gone::timer_told(old),
{
    assert(call_at(old, new, t));
    lemma_call_led(old, new, t);
    lemma_kept_receive(old, d, path, t, r, new, ev);
    lemma_cut_receive(old, d, path, t, r, new, ev);
    reveal(tp_kept);
    let (a, b, i) = (old.h3s.conn.ld, new.h3s.conn.ld, old.log.len());
    let now = clamped(t, old.h3s.conn.now);
    reveal(cut);
    let (m, z) = lemma_around_cut(a, b, new.log, i, k, k2, now);
    let p = new.log[k]->Got_p;
    let seen = new.log[k]->Got_seen;
    let (xs, none) = (of_kind(p.kind, p.frames), Seq::<(PacketKind, SpecFrame)>::empty());
    let tp = quictls_tp(new.log.take(k), seen);
    lemma_frames_nil(a, m, none, now, tp);
    lemma_frames_cat(a, m, z, none, xs, now, tp);
    assert(none + xs =~= xs);
    z
}

/// Entries whose packets are all deaf took no step that a frame decides.
proof fn lemma_ran_deaf_all(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
        forall|v: int| i <= v < b.len() && (#[trigger] b[v]) is Got ==> deaf_frames(b[v]->Got_p.frames),
    ensures
        ld_idle(o, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() > i {
        let c = b.drop_last();
        let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
        assert forall|v: int| i <= v < c.len() && (#[trigger] c[v]) is Got implies deaf_frames(c[v]->Got_p.frames) by {
            assert(c[v] == b[v]);
        }
        lemma_ran_deaf_all(o, m, c, i, now);
        if b.last() is Got {
            assert(b[b.len() - 1] == b.last());
            lemma_frames_deaf(m, n, b.last()->Got_p.kind, b.last()->Got_p.frames, now, quictls_tp(c, b.last()->Got_seen));
        }
        lemma_idle_cat(o, m, n);
    }
}

/// The steps around those of the last packet, the `k`th entry's.
proof fn lemma_around_last(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64) -> (r: (LdRun, LdRun))
    requires
        log_ran(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got,
        forall|v: int| k < v < b.len() ==> !((#[trigger] b[v]) is Got),
    ensures
        log_ran(o, r.0, b.take(k), i, now),
        entry_ran(r.0, r.1, b.take(k), b[k], now),
        ld_idle(r.1, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    let c = b.drop_last();
    let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
    if k == b.len() - 1 {
        assert(b.take(k) =~= c);
        lemma_idle_refl(n);
        (m, n)
    } else {
        assert(c[k] == b[k]);
        assert forall|v: int| k < v < c.len() implies !((#[trigger] c[v]) is Got) by {
            assert(c[v] == b[v]);
        }
        let r = lemma_around_last(o, m, c, i, k, now);
        assert(c.take(k) =~= b.take(k));
        assert(!(b[b.len() - 1] is Got));
        lemma_idle_cat(r.1, m, n);
        r
    }
}

/// ... of a history that a call cut: the last packet did the first `f` of its frames.
proof fn lemma_last_cut(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64) -> (r: (LdRun, LdRun, int))
    requires
        log_cut(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got,
        forall|v: int| k < v < b.len() ==> !((#[trigger] b[v]) is Got),
    ensures
        0 <= r.2 <= b[k]->Got_p.frames.len(),
        log_ran(o, r.0, b.take(k), i, now),
        ld_frames(r.0, r.1, of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames.take(r.2)), now, quictls_tp(b.take(k), b[k]->Got_seen)),
        ld_idle(r.1, n),
{
    assert(exists|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m)) by {
        reveal(log_cut);
    }
    let (j, m) = choose|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m);
    assert(k <= j) by {
        if j < k {
            assert(!(b[k] is Got));
        }
    }
    let p = b[k]->Got_p;
    let xs = of_kind(p.kind, p.frames);
    let tp = quictls_tp(b.take(k), b[k]->Got_seen);
    if j == k {
        assert(exists|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, tp)) by {
            reveal(ld_upto);
        }
        let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, tp);
        assert(xs.take(f) =~= of_kind(p.kind, p.frames.take(f)));
        lemma_idle_refl(n);
        (m, n, f)
    } else {
        assert(j == b.len()) by {
            if j < b.len() {
                assert(b[j] is Got);
            }
        }
        assert(b.take(j) =~= b);
        let r = lemma_around_last(o, m, b, i, k, now);
        lemma_idle_cat(r.1, m, n);
        assert(p.frames.take(p.frames.len() as int) =~= p.frames);
        (r.0, r.1, p.frames.len() as int)
    }
}

/// The steps of the call that ended the connection by a packet `k` after packets whose frames loss recovery does nothing for: those of the
/// entries before `k`, to `r.0`, which no frame decided, then the first `r.2` frames of the packet, to `r.1`.
pub proof fn lemma_lead_last(old: SpecQuicServer, d: Seq<u8>, path: PathId, t: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, k: int) -> (res: (LdRun, LdRun, int))
    requires
        receive_step(old, d, path, t, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        crate::api_spec::tls_broke::unfed(old.log, new.log),
        old.log.len() <= k < new.log.len(),
        new.log[k] is Got,
        forall|v: int| old.log.len() <= v < k && (#[trigger] new.log[v]) is Got ==> deaf_frames(new.log[v]->Got_p.frames),
        forall|v: int| k < v < new.log.len() ==> !((#[trigger] new.log[v]) is Got),
    ensures
        ({
            let p = new.log[k]->Got_p;
            let now = clamped(t, old.h3s.conn.now);
            &&& 0 <= res.2 <= p.frames.len()
            &&& log_ran(old.h3s.conn.ld, res.0, new.log.take(k), old.log.len(), now)
            &&& ld_idle(old.h3s.conn.ld, res.0)
            &&& ld_frames(res.0, res.1, of_kind(p.kind, p.frames.take(res.2)), now, quictls_tp(new.log.take(k), new.log[k]->Got_seen))
            &&& ld_idle(res.1, new.h3s.conn.ld)
        }),
        new.h3s.conn.hs.peer_tp == old.h3s.conn.hs.peer_tp,
        conn_ld_ok(old.h3s.conn) && conn_ld_ok(new.h3s.conn),
        crate::api_spec::qs_gone::timer_told(old),
{
    assert(call_at(old, new, t));
    lemma_call_led(old, new, t);
    lemma_kept_receive(old, d, path, t, r, new, ev);
    lemma_cut_receive(old, d, path, t, r, new, ev);
    reveal(tp_kept);
    let (a, b, i) = (old.h3s.conn.ld, new.h3s.conn.ld, old.log.len());
    let now = clamped(t, old.h3s.conn.now);
    reveal(cut);
    let res = lemma_last_cut(a, b, new.log, i, k, now);
    let c = new.log.take(k);
    assert forall|v: int| i <= v < c.len() && (#[trigger] c[v]) is Got implies deaf_frames(c[v]->Got_p.frames) by {
        assert(c[v] == new.log[v]);
    }
    lemma_ran_deaf_all(a, res.0, c, i, now);
    res
}

} // verus!
