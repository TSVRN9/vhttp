//! D3 after the client's close (`master::theirs_last`, RFC 9000 §10.2): a life that took in a packet with a CONNECTION_CLOSE sends only its own
//! close from then on, and that again only for an error in front of the client's close, in the packet that brought it. Behind each datagram there is a connection (`grounds.rs`); quic's record of it says that the
//! client's close came in the last packet, and that a close of ours is then for a frame before it (`conn_lawful`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::{lemma_took_alike, took};
use crate::credit::lemma_pkts_norm;
use crate::exact::lives_are;
use crate::first_ended::{lemma_ground_first, lemma_no_close};
use crate::grounds::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::judged::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::reasons::lemma_began;
use crate::tp_ids::ids_told;
use crate::shut::recorded;
use crate::theorem::*;
use crate::why_run::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::codes::*;
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::rfc_conn::{all_judged, conn_lawful, frame_may, lawful_at, none_closes, pkt_frames, rx_of, Ends, RxFr};
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::tls_broke::clean;

verus! {

/// A close is one of the frames.
proof fn lemma_close_at(fs: Seq<Fr>) -> (i: int)
    requires
        last_close(fs) is Some,
    ensures
        0 <= i < fs.len(),
        fs[i].f is ConnectionClose,
    decreases fs.len(),
{
    if fs.last().f is ConnectionClose {
        fs.len() - 1
    } else {
        lemma_close_at(fs.drop_last())
    }
}

/// No RFC lets a frame end the connection with NO_ERROR, nor with the code that stands for an application's.
#[verifier::spinoff_prover]
proof fn lemma_may_code(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, x: RxFr, c: u64)
    requires
        frame_may(p, g, log, x, c),
    ensures
        c != NO_ERROR && c != APPLICATION_ERROR,
{
}

/// The close of a connection that took in the client's.
#[verifier::spinoff_prover]
proof fn lemma_their_end(v: SpecConn, app: bool, c: u64)
    requires
        conn_lawful(v),
        !none_closes(v.rx_log),
        v.v_close_spec() matches Some((b, x, _)) && b == app && x == c,
    ensures
        !app && c != NO_ERROR && c != APPLICATION_ERROR,
{
    hide(frame_may);
    reveal(conn_lawful);
    let end = choose|end: Option<int>| #[trigger] lawful_at(v, end);
    if let Some(j) = end {
        let x = v.rx_log.last();
        let add = pkt_frames(quic::rfc_conn::pkt_cut(x, j + 1));
        lemma_may_code(quic::rfc_conn::ends_of(v), rx_of(v.rx_log.drop_last()) + add.drop_last(), v.out_log.take(x.sent as int), add.last(), c);
    }
}

/// One datagram.
#[verifier::spinoff_prover]
proof fn lemma_ground_theirs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, q: SpecQuicServer)
    requires
        ground(h, cfg.chains, l.tp, a, ps, q),
        last_close(frames_in(h, a)) is Some,
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
    ensures
        only_closes(ps),
        frame_theirs(h, cfg, l, a, ps),
{
    hide(broke_first);
    hide(first_ended);
    reveal(ground);
    let v = q.h3s.conn;
    assert(!none_closes(v.rx_log)) by {
        assert(took(h, a, v.rx_log)) by {
            reveal(pkts_told);
            lemma_pkts_norm(raw(h, a));
            lemma_pkts_norm(q.log);
        }
        lemma_took_alike(h, a, v.rx_log);
        let i = lemma_close_at(frames_in(h, a));
        assert(rx_of(v.rx_log)[i].k == frames_in(h, a)[i].k);
        if none_closes(v.rx_log) {
            lemma_no_close(v.rx_log, i);
        }
    }
    if !only_closes(ps) {
        reveal(clean);
        assert(false);
    }
    assert forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() implies (#[trigger] ps[m].frames[x] matches
        SpecFrame::ConnectionClose { app, error_code, .. } ==> !app && error_code != NO_ERROR && error_code != APPLICATION_ERROR) by {
        if ps[m].frames[x] is ConnectionClose {
            let c = v.v_close_spec()->0;
            lemma_their_end(v, c.0, c.1);
        }
    }
    assert forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() implies (#[trigger] ps[m].frames[x] matches
        SpecFrame::ConnectionClose { error_code, .. } ==> broke_first(h, cfg, l, a, error_code)) by {
        if ps[m].frames[x] is ConnectionClose {
            let c = v.v_close_spec()->0;
            lemma_their_end(v, c.0, c.1);
            lemma_ground_first(h, cfg, l, a, ps, q, c.0, c.1);
        }
    }
}

/// What the server's own lives keep, which is more than `master::after_theirs` asks: a close goes out again only for a frame.
pub open spec fn frame_theirs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    &&& in_error(ps)
    &&& forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() ==> (#[trigger] ps[m].frames[x] matches SpecFrame::ConnectionClose {
        error_code,
        ..
    } ==> broke_first(h, cfg, l, a, error_code))
}

pub open spec fn theirs_framed(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> (last_close(frames_in(h, l.acts.take(n))) is Some
        ==> only_closes(ps) && (closed_by_us(h, l.acts.take(n)) is Some ==> frame_theirs(h, cfg, l, l.acts.take(n), ps))))
}

#[verifier::spinoff_prover]
pub proof fn lemma_frame_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        frame_theirs(h, cfg, l, a, ps),
    ensures
        ours_first(h, cfg, l, a, ps),
{
    hide(broke_first);
    assert forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() implies (#[trigger] ps[m].frames[x] matches
        SpecFrame::ConnectionClose { app, error_code, .. } ==> close_in_front(h, cfg, l, a, ps[m].kind, app, error_code)) by {
    }
}

/// What `after_theirs` says of one close frame sent once the server had closed: it has a reason in front of the client's close.
#[verifier::spinoff_prover]
pub proof fn lemma_again_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, m: int, x: int)
    requires
        after_theirs(h, cfg, l, a, ps),
        closed_by_us(h, a) is Some,
        0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
    ensures
        close_in_front(h, cfg, l, a, ps[m].kind, ps[m].frames[x]->ConnectionClose_app, ps[m].frames[x]->ConnectionClose_error_code),
{
    hide(close_in_front);
    hide(closed_by_us);
}

/// `theirs_last` of one datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_last_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        theirs_last(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        last_close(frames_in(h, l.acts.take(n))) is Some,
    ensures
        after_theirs(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps),
{
    hide(after_theirs);
    hide(only_closes);
    hide(frames_in);
    hide(last_close);
}

/// The same of `theirs_last`, for the close frame `ps[m].frames[x]`.
#[verifier::spinoff_prover]
pub proof fn lemma_again_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, a: Seq<Act>, ps: Seq<SpecOutPacket>, m: int, x: int)
    requires
        theirs_last(h, cfg, l),
        0 <= n < l.acts.len(),
        a == l.acts.take(n),
        l.acts[n] is Sent && ps == l.acts[n]->Sent_ps,
        last_close(frames_in(h, a)) is Some,
        closed_by_us(h, a) is Some,
        0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
    ensures
        close_in_front(h, cfg, l, a, ps[m].kind, ps[m].frames[x]->ConnectionClose_app, ps[m].frames[x]->ConnectionClose_error_code),
{
    hide(theirs_last);
    hide(close_in_front);
    hide(after_theirs);
    hide(frames_in);
    hide(last_close);
    hide(closed_by_us);
    lemma_last_at(h, cfg, l, n);
    lemma_again_frame(h, cfg, l, a, ps, m, x);
}

/// `theirs_last` of the statement, of one life.
pub proof fn lemma_proved_last(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int)
    requires
        accounts_proved(h, cfg, ls),
        0 <= k < ls.len(),
    ensures
        theirs_last(h, cfg, ls[k]),
{
    hide(theirs_last);
}

/// No close that tells of no error has a reason in front of the client's.
#[verifier::spinoff_prover]
pub proof fn lemma_no_error_no_reason(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: quic::payload::PacketKind, app: bool, c: u64)
    requires
        app && c == h3::codes::H3_NO_ERROR || !app && (c == NO_ERROR || c == APPLICATION_ERROR && k is OneRtt),
    ensures
        !close_in_front(h, cfg, l, a, k, app, c),
{
    hide(broke_first);
    if app {
        assert(!h3_stopped_first(h, l, a, c)) by {
            reveal(h3_stopped_first);
        }
    }
}

/// So of the statement's own clause.
#[verifier::spinoff_prover]
pub proof fn lemma_framed_last(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        theirs_framed(h, cfg, l),
    ensures
        theirs_framed(h, cfg, l),
{
    hide(broke_first);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> (last_close(frames_in(h, l.acts.take(n)))
        is Some ==> only_closes(ps) && after_theirs(h, cfg, l, l.acts.take(n), ps))) by {
        if let Act::Sent { ps, .. } = l.acts[n] {
            let a = l.acts.take(n);
            if last_close(frames_in(h, a)) is Some && closed_by_us(h, a) is Some {
                lemma_frame_first(h, cfg, l, a, ps);
            }
        }
    }
}

/// A life with a connection behind each datagram.
#[verifier::spinoff_prover]
proof fn lemma_life_theirs(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, j: int, l: Life)
    requires
        life_grounded(h, cfg, o, j, l),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
    ensures
        theirs_framed(h, cfg, l),
{
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> (last_close(frames_in(h, l.acts.take(n)))
        is Some ==> only_closes(ps) && (closed_by_us(h, l.acts.take(n)) is Some ==> frame_theirs(h, cfg, l, l.acts.take(n), ps)))) by {
        assert(grounded(h, cfg, o, j, l, n));
        if l.acts[n] is Sent && last_close(frames_in(h, l.acts.take(n))) is Some {
            let (a, ps) = (l.acts.take(n), l.acts[n]->Sent_ps);
            if n == 0 {
                assert(frames_in(h, a).len() == 0);
            }
            assert(exists|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, a, ps, q)) by {
                reveal(grounded);
            }
            let q = choose|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, a, ps, q);
            lemma_ground_theirs(h, cfg, l, a, ps, q);
        }
    }
}

/// `theirs_last` of every life of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_theirs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        theirs_framed(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let o = crate::exact::led_of(run, units, units.len() as int).0.owner;
    lemma_grounds_upto(h, cfg, run, units, units.len() as int);
    assert(life_grounded(h, cfg, o, j, ls[j])) by {
        reveal(lives_are);
    }
    lemma_began(h, cfg, ls, j);
    lemma_life_theirs(h, cfg, o, j, ls[j]);
}

} // verus!
