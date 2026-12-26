//! An open connection has heard no error on the client's unidirectional streams: the bytes read of each, its FIN and the streams the
//! others opened are none that RFC 9114 or RFC 9204 ends a connection for (`rfc_uni_stream`), or h3 had closed (`uni_said`,
//! `h3_seen_ok`). The master theorem says so of the server's lives (D2, crates/shell closed_h3.rs).
use vstd::prelude::*;

use crate::api_spec::h3s_closes::{heard_opened, heard_seen};
use crate::api_spec::h3s_view::SpecH3Server;
use crate::h3_server_api::h3s_held_ok;
use crate::h3s_fed::*;
use crate::h3s_heard::*;
use crate::h3s_rxall::*;
use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
use crate::frame::SpecFrame;
use crate::h3_server_api::{h3s_bytes_ok, h3s_bytes_on};
use crate::h3s_relall::stop_waits;
use crate::recv_stream::{event_views, lemma_recv_inv, rfc_recv, terminal, SpecStreamEvent};
use crate::streams::{cut_off, end_took, part_took, rx_of, stop_asked, stop_in, Streams};
use h3::api_spec::h3_req_ends::{lemma_empty_fine, req_bad};
use h3::api_spec::h3_vocab::v_rejected_id;
use h3::api_spec::h3_refused::{h3_seen_ok, lemma_uni_seen_own, seen_has};
use h3::conn::critical;
use h3::uni::{kind_of_bytes, rfc_uni_stream, UniKind};

verus! {

/// What was read of the unidirectional stream `x` is no error.
pub open spec fn uni_fine(v: SpecH3Server, x: u64) -> bool {
    rfc_uni_stream(v.v_heard(x), h3s_read(v, x).1, heard_seen(v.heard, x)).1 is None
}

/// A stream of no critical kind that is no push stream has no error, ended or not.
proof fn lemma_plain_fine(b: Seq<u8>)
    requires
        !critical(kind_of_bytes(b)),
        !uni_push(b),
    ensures
        forall|fin: bool, s: h3::uni::SeenUni| (#[trigger] rfc_uni_stream(b, fin, s)).1 is None,
{
}

/// The critical stream `x` is the only one of its type.
proof fn lemma_only_one(v: SpecH3Server, x: u64)
    requires
        h3_seen_ok(v.h3),
        uni_said(v.h3, v.heard),
        !v.h3.v_closed(),
        x % 4 == 2,
        v.h3.v_uni_known(x),
        critical(kind_of_bytes(v.v_heard(x))),
    ensures
        !seen_has(heard_seen(v.heard, x), kind_of_bytes(v.v_heard(x))),
        !seen_has(v.h3.v_uni_hist(x).1, kind_of_bytes(v.v_heard(x))),
        v.h3.v_uni_hist(x).0 == v.v_heard(x),
{
    reveal(h3_seen_ok);
    reveal(uni_said);
    let k = kind_of_bytes(v.v_heard(x));
    assert(uni_one(v.h3, (v.heard)(x), x));
    if heard_opened(v.heard, x, k) {
        let y = choose|y: u64| y != x && y % 4 == 2 && kind_of_bytes(#[trigger] (v.heard)(y)) == k;
        assert(uni_one(v.h3, (v.heard)(y), y));
        assert(v.h3.v_uni_known(y) && v.h3.v_uni_known(x));
    }
}

/// `uni_fine` of every one, while the connection is open.
pub proof fn lemma_uni_fine(v: SpecH3Server, x: u64)
    requires
        h3s_held_ok(v),
        v.conn.v_phase_spec() is Open,
        x % 4 == 2,
    ensures
        uni_fine(v, x),
{
    hide(rfc_uni_stream);
    let b = v.v_heard(x);
    reveal(h3s_rx_ok);
    assert(uni_one(v.h3, b, x)) by {
        reveal(uni_said);
        assert(uni_one(v.h3, (v.heard)(x), x));
    }
    if v.h3.v_uni_known(x) && critical(kind_of_bytes(b)) {
        lemma_only_one(v, x);
        let own = v.h3.v_uni_hist(x).1;
        lemma_uni_seen_own(b, false, own, heard_seen(v.heard, x));
        if let Some(s) = v.conn.streams.streams {
            assert(h3s_read_on(v, s, x));
        }
    } else {
        if uni_push(b) {
            lemma_push_err(b, false, v.h3.v_uni_hist(x).1);
        }
        lemma_plain_fine(b);
    }
}

/// What was read of request stream `x` of an open connection is no connection error, unless h3 rejects the stream, which it had not accepted, by its last GOAWAY.
#[verifier::spinoff_prover]
pub proof fn lemma_req_fine(v: SpecH3Server, x: u64)
    requires
        h3s_held_ok(v),
        v.conn.v_phase_spec() is Open,
        x % 4 == 0,
    ensures
        !req_bad(v.v_heard(x), h3s_read(v, x).1) || v.h3.v_goaways().len() > 0 && x >= v.h3.v_goaways().last()
            && !crate::h3s_tops::h3s_accepted(v.h3, x),
{
    assert(heard_read(v, x)) by { reveal(h3s_heard_ok) }
    if v.conn.streams.streams is None {
        assert(v.v_heard(x) =~= Seq::<u8>::empty());
        lemma_empty_fine(h3s_read(v, x).1);
    } else {
        lemma_req_read(v, x);
        if v_rejected_id(v.h3, x) {
            reveal(h3::api::h3_ctrl_ok);
            let g = v.h3.v_goaways();
            assert(g[g.len() - 1] == g.last());
        }
    }
}

/// h3 of an open connection tracks the client's critical streams, and what it was given of them did not end them.
#[verifier::spinoff_prover]
proof fn lemma_critical_on(v: SpecH3Server, s: Streams, x: u64)
    requires
        h3s_held_ok(v),
        v.conn.v_phase_spec() is Open,
        v.conn.streams.streams == Some(s),
        v.conn.streams.events.len() == 0,
        x % 4 == 2,
        critical(kind_of_bytes(v.v_heard(x))),
    ensures
        !terminal(s.rx_spec(x).state),
{
    hide(rfc_uni_stream);
    assert(uni_one(v.h3, (v.heard)(x), x)) by { reveal(uni_said) }
    assert(h3s_read_on(v, s, x)) by { reveal(h3s_rx_ok) }
    lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
    let evs = s.rx_spec(x).events;
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(v.conn.streams.events) =~= none);
    assert(rx_of(none, x) =~= none);
    assert(evs.take(evs.len() as int) =~= evs);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If either control stream is closed at any point, this MUST be
//# treated as a connection error of type H3_CLOSED_CRITICAL_STREAM.
/// An open connection's streams took the frames `fs` since they were made, and its HTTP/3 was told all that came: then no
/// RESET_STREAM cut a critical stream of the client's off (RFC 9204 §4.2 the same of QPACK's).
#[verifier::spinoff_prover]
pub proof fn lemma_critical_whole(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        h3s_held_ok(v),
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        v.conn.streams.streams is Some ==> v.conn.streams.events.len() == 0,
        x % 4 == 2,
        critical(kind_of_bytes(v.v_heard(x))),
    ensures
        !cut_off(rfc_recv(x, 0, Seq::empty()), fs, x),
{
    assert(rx_run_one(c0, v.conn, fs, x)) by { reveal(conn_rx_run) }
    lemma_fresh_part(x);
    if let Some(s) = v.conn.streams.streams {
        lemma_critical_on(v, s, x);
    }
}

/// Nor did the client refuse our control stream, the first unidirectional stream we open.
#[verifier::spinoff_prover]
pub proof fn lemma_control_wanted(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>)
    requires
        h3s_held_ok(v),
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        v.conn.streams.streams is Some ==> v.conn.streams.events.len() == 0,
    ensures
        !stop_asked(fs, 3),
{
    assert(rx_run_one(c0, v.conn, fs, 3)) by { reveal(conn_rx_run) }
    if let Some(s) = v.conn.streams.streams {
        assert(h3s_bytes_on(v, 3)) by { reveal(h3s_bytes_ok) }
        assert(event_views(v.conn.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    }
}

} // verus!
