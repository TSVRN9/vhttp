//! Why our sending part of a request stream of an open connection was reset, read off the frames the connection took, the bytes HTTP/3
//! read of the stream and what it holds of the client's SETTINGS (`cut_why`): the client asked for it or reset the stream; the bytes are a
//! stream error; a GOAWAY excluded the request; or no response fits the limit the client gives, or not the one it was owed. The shell
//! says from it that a server that owes a response has not cut its stream off (crates/shell/src/not_cut.rs).
use vstd::prelude::*;

use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::frame::SpecFrame;
use crate::h3_server_api::{h3s_held_ok, refusal_ok};
use crate::h3s_fed::*;
use crate::h3s_heard::*;
use crate::h3s_rxall::*;
use crate::h3s_why::*;
use crate::recv_stream::{data_of, event_views, lemma_recv_inv, SpecStreamEvent};
use crate::streams::{frame_set, rst_in, rx_of};
use h3::api_spec::h3_limit::{h3_lim_ok, lim_one};
use h3::api_spec::h3_refused::{h3_seen_ok, lemma_uni_no_err, lemma_uni_seen_own, tight};
use h3::conn::{critical, events_fs};
use h3::request::{rfc_request_stream, ReqError};
use h3::uni::{kind_of_bytes, rfc_uni_stream, SeenUni, UniKind};

verus! {

/// Request stream `x` of `v`, which took the frames `fs`: why it is cut off (module doc).
pub open spec fn cut_why(v: SpecH3Server, fs: Seq<SpecFrame>, x: u64) -> bool {
    ||| exists|c: u64| fs.contains(#[trigger] stop_of(x, c))
    ||| rst_in(fs, x)
    ||| rfc_request_stream(v.v_heard(x), h3s_read(v, x).1).1 matches Some(ReqError::Stream(_))
    ||| v.h3.v_goaways().len() > 0 && x >= v.h3.v_goaways().last()
    ||| tight(v.h3.v_peer_max_field_section())
    ||| v.refused.contains_key(x) && refusal_ok(v.h3.v_peer_max_field_section(), v.refused[x])
}

pub open spec fn stop_of(x: u64, c: u64) -> SpecFrame {
    SpecFrame::StopSending { stream_id: x, error_code: c }
}

/// Our own reset, from its reason (`reset_why`), of a stream whose events HTTP/3 has all had: what was read is what the reason speaks of.
#[verifier::spinoff_prover]
proof fn lemma_ours_why(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        v.conn.v_events_spec().len() == 0,
        v.conn.streams.streams is Some,
        !v.h3.v_closed(),
        heard_read(v, x),
        reset_why(v.conn.streams.streams->0.rx_spec(x).events, grounds(v.h3, v.refused), x, v.conn.streams.streams->0.reset_code(x)->0),
    ensures
        cut_why(v, fs, x),
{
    let s = v.conn.streams.streams->0;
    let (e, g, c) = (s.rx_spec(x).events, grounds(v.h3, v.refused), s.reset_code(x)->0);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(v.conn);
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(v.conn.streams.events) =~= none);
    assert(rx_of(none, x) =~= none);
    assert(rx_fed(v.conn, s, none, x) =~= e);
    assert(v.v_heard(x) == data_of(e));
    if rx_over(e) && e.last() is Reset {
        assert(rx_run_one(c0, v.conn, fs, x)) by {
            reveal(conn_rx_run);
        }
        lemma_fresh_part(x);
        lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
        assert(rst_in(fs, x));
    } else {
        assert(why_trace(e, g.gs, x).req[x] == data_of(e));
        assert(h3s_read(v, x).1 == (rx_over(e) && e.last() is Data));
        if g.refused.contains(x) {
            assert(refusal_ok(v.h3.v_peer_max_field_section(), v.refused[x]));
        }
    }
}

/// A request stream of an open connection whose events HTTP/3 has all had, and our sending part of which was reset.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_why(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        h3s_held_ok(v),
        v.conn.v_phase_spec() is Open,
        v.conn.v_events_spec().len() == 0,
        v.conn.streams.streams matches Some(s) && s.send_reset(x) && (s.reset_ours(x) ==> reset_why(
            s.rx_spec(x).events,
            grounds(v.h3, v.refused),
            x,
            s.reset_code(x)->0,
        )),
    ensures
        cut_why(v, fs, x),
{
    let s = v.conn.streams.streams->0;
    if s.reset_ours(x) {
        assert(heard_read(v, x)) by {
            reveal(h3s_heard_ok);
        }
        lemma_ours_why(c0, v, fs, x);
    } else {
        crate::streams::lemma_reset_rec(s, x);
        assert(rx_run_one(c0, v.conn, fs, x)) by {
            reveal(conn_rx_run);
        }
        let r = s.reset_rec(x)->0;
        assert(crate::streams::stop_echoed(frame_set(fs), x, r.0));
        let c = choose|e: u64| #[trigger] frame_set(fs).contains(SpecFrame::StopSending { stream_id: x, error_code: e }) && r.0 == crate::send_stream::echo_code(e);
        assert(fs.contains(stop_of(x, c)));
    }
}

/// HTTP/3 has heard no request where it has not started.
pub proof fn lemma_heard_started(v: SpecH3Server, x: u64)
    requires
        h3s_held_ok(v),
        x % 4 == 0,
        v.v_heard(x).len() > 0,
    ensures
        v.started,
{
    assert(crate::h3s_tops::top_one(v.h3, (v.emitted)(x), (v.heard)(x), x)) by {
        reveal(crate::h3s_tops::tops_ok);
    }
}

/// The limit HTTP/3 of an open connection holds the client to is what the bytes heard on the client's one control stream say.
#[verifier::spinoff_prover]
pub proof fn lemma_limit_heard(v: SpecH3Server) -> (y: u64)
    requires
        h3s_held_ok(v),
        v.conn.v_phase_spec() is Open,
        v.h3.v_peer_max_field_section() is Some,
    ensures
        y % 4 == 2,
        v.v_heard(y).len() > 0,
        kind_of_bytes(v.v_heard(y)) is Control,
        forall|z: u64| z % 4 == 2 && z != y ==> !(kind_of_bytes(#[trigger] v.v_heard(z)) is Control),
        forall|s: SeenUni| !s.control ==> events_fs((#[trigger] rfc_uni_stream(v.v_heard(y), false, s)).0, None) == v.h3.v_peer_max_field_section(),
{
    reveal(h3_lim_ok);
    reveal(h3_seen_ok);
    reveal(uni_said);
    let h = v.h3;
    assert(!h.v_closed());
    assert(h3::api_spec::h3_refused::seen_has(h.v_uni_seen(), UniKind::Control));
    let y = choose|y: u64| #[trigger] h.v_uni_known(y) && kind_of_bytes(h.v_uni_hist(y).0) == UniKind::Control;
    assert(lim_one(h, y));
    assert(uni_one(h, (v.heard)(y), y));
    let own = h.v_uni_hist(y).1;
    assert forall|s: SeenUni| !s.control implies events_fs((#[trigger] rfc_uni_stream(v.v_heard(y), false, s)).0, None)
        == h.v_peer_max_field_section() by {
        lemma_uni_no_err(v.v_heard(y), false, own);
        lemma_uni_seen_own(v.v_heard(y), false, s, own);
    }
    assert forall|z: u64| z % 4 == 2 && z != y implies !(kind_of_bytes(#[trigger] v.v_heard(z)) is Control) by {
        assert(uni_one(h, (v.heard)(z), z));
    }
    assert(wire::varint::rfc_varint_decode(Seq::<u8>::empty()) is None);
    if v.v_heard(y).len() == 0 {
        assert(v.v_heard(y) =~= Seq::<u8>::empty());
    }
    y
}

} // verus!
