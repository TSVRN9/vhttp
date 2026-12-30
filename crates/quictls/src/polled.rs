//! What a `transmit_step` that sent a datagram is of the connection: one `Connection::poll_transmit`, from a connection with the same log of
//! packets processed (`lemma_step_poll`). The clauses of quic's `conn_step_poll_transmit` are then read one at a time.
#![allow(unused_imports)]
use vstd::prelude::*;

use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
use quic::datagram::{out_datagram_len, PathId, SpecOutDatagram, MAX_DATAGRAM};
use quic::lifecycle::Phase;

use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::SpecQuicServer;
use crate::qsg::recs::last_dgram;

verus! {

/// `poll_transmit` took `o` to `c` and gave `d` at `now`.
#[verifier::opaque]
pub open spec fn poll_gave(o: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram) -> bool {
    conn_step_poll_transmit(o, c, now, Some(d))
}

/// `o` is the connection `p`, or `p` closed by the glue before the poll: because its keys have sealed all they may, or because no record
/// is free for a frame that must go (`conn_table_stuck`; `qs_poll_close`).
#[verifier::opaque]
pub open spec fn poll_from(p: SpecConn, o: SpecConn, now: u64) -> bool {
    o == p || p.v_phase_spec() is Open && (conn_step_close(p, o, quic::codes::AEAD_LIMIT_REACHED, false, Seq::empty(), now)
        || quic::conn::conn_table_stuck(p) && conn_step_close(p, o, quic::codes::INTERNAL_ERROR, false, Seq::empty(), now))
}

/// The poll behind a step that sent `out` on `path`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_poll(old: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>) -> (o: SpecConn)
    requires
        transmit_step(old, now, new, Some(path), out),
    ensures
        poll_gave(o, new.h3s.conn, now, last_dgram(new)),
        poll_from(old.h3s.conn, o, now),
        last_dgram(new).path == path,
        out.len() <= out_datagram_len(last_dgram(new)) <= MAX_DATAGRAM,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, Some(path), out);
    assert(i.h3s == old.h3s);
    assert(poll_from(old.h3s.conn, m.h3s.conn, now)) by {
        reveal(poll_from);
    }
    lemma_kp_poll(m, now, new, path, out);
    m.h3s.conn
}

#[verifier::spinoff_prover]
proof fn lemma_kp_poll(m: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, new, Some(path), out),
    ensures
        poll_gave(m.h3s.conn, new.h3s.conn, now, last_dgram(new)),
        last_dgram(new).path == path,
        out.len() <= out_datagram_len(last_dgram(new)) <= MAX_DATAGRAM,
{
    hide(v_transmit_ok);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (dg matches Some(x) ==> Some(path) == Some(
        x.path,
    )) && dg is Some;
    let (a, b) = (m.h3s.conn, new.h3s.conn);
    assert(conn_step_poll_transmit(a, b, now, dg)) by {
        reveal(h3s_step_transmit);
    }
    assert(b.v_out_log() == a.v_out_log().push(dg->0)) by {
        reveal(conn_step_poll_transmit);
    }
    assert(last_dgram(new) == dg->0);
    reveal(poll_gave);
}

/// A datagram sent with a PATH_CHALLENGE or a PATH_RESPONSE (RFC 9000 §8.2.1, §8.2.2): the connection was open and held its path, and the
/// datagram has 1200 bytes, or the path's history no room for them and nothing sent, and it is not the handshake's
/// path with a Handshake packet processed.
#[verifier::spinoff_prover]
pub proof fn lemma_step_sized(old: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(path), out),
        quic::conn::carries_path_frame(last_dgram(new)),
    ensures
        old.h3s.conn.v_phase_spec() is Open,
        old.h3s.conn.paths.paths.has(path),
        out_datagram_len(last_dgram(new)) == 1200 || {
            let t = quic::api_spec::path_heard::tr(old.h3s.conn.paths.paths, path);
            &&& quic::amp::lacks_room(t, 1200) && quic::amp::sent_sum(t) == 0
            &&& !(path == old.h3s.conn.hs.hs_path && quic::api_spec::hs_home::hs_in(old.h3s.conn.rx_log))
        },
{
    let o = lemma_step_poll(old, now, new, path, out);
    reveal(poll_gave);
    assert(quic::api_spec::conn_fed::trs_lawful(old.h3s.conn)) by {
        reveal(transmit_step);
        reveal(both_kept);
    }
    if o != old.h3s.conn {
        reveal(poll_from);
        let code = if conn_step_close(old.h3s.conn, o, quic::codes::AEAD_LIMIT_REACHED, false, Seq::empty(), now) {
            quic::codes::AEAD_LIMIT_REACHED
        } else {
            quic::codes::INTERNAL_ERROR
        };
        lemma_closed_only(old.h3s.conn, o, new.h3s.conn, code, now, last_dgram(new));
        assert(false);
    }
    quic::api_spec::conn_counted::lemma_path_sized(o, new.h3s.conn, now, last_dgram(new));
    if quic::api_spec::hs_home::hs_in(o.rx_log) {
        assert(quic::api::conn::conn_inv(o)) by {
            reveal(transmit_step);
            reveal(both_kept);
        }
        quic::api_spec::hs_home::lemma_hs_valid(o);
    }
}

/// No datagram is empty.
pub proof fn lemma_step_some(old: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(path), out),
    ensures
        out_datagram_len(last_dgram(new)) > 0,
{
    let o = lemma_step_poll(old, now, new, path, out);
    reveal(poll_gave);
    let d = last_dgram(new);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(o, new.h3s.conn, d);
    assert(d.packets.len() > 0);
}

/// A connection just closed sends nothing but its close.
proof fn lemma_closed_only(p: SpecConn, o: SpecConn, v: SpecConn, code: u64, now: u64, d: SpecOutDatagram)
    requires
        conn_step_close(p, o, code, false, Seq::empty(), now),
        p.v_phase_spec() is Open,
        conn_step_poll_transmit(o, v, now, Some(d)),
    ensures
        !quic::conn::carries_path_frame(d),
{
}

} // verus!
