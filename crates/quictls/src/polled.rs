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

/// `o` is the connection `p`, or `p` closed because its keys have sealed all they may.
#[verifier::opaque]
pub open spec fn poll_from(p: SpecConn, o: SpecConn, now: u64) -> bool {
    o == p || p.v_phase_spec() is Open && conn_step_close(p, o, quic::codes::AEAD_LIMIT_REACHED, false, Seq::empty(), now)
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
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, Some(path), out);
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

} // verus!
