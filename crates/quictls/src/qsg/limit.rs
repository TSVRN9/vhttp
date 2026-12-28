//! A datagram that takes the connection past the integrity limit ends it in the same call (RFC 9001 §6.6): the count of packets that failed
//! does not fall inside the call while the keys are held, so the close that is due after the walk is still due at the call's own check.
//! A packet that such a walk left out was therefore left out by a connection that ended.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rans::*;
#[cfg(verus_keep_ghost)]
use super::worn::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_keyed::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_met::past_limit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::{is_tls, no_rx};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::log_ext;
#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_ran::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[allow(unused_imports)]
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[allow(unused_imports)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecOutDatagram};
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[allow(unused_imports)]
use quic::tp::TransportParams;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::{installed, installs, one_rtt_from};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_taken::{rx_ext, rx_logged};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::largest3;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[allow(unused_imports)]
use quic::protect::*;
#[allow(unused_imports)]
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_drops::{cx_of, lemma_tail_quiet};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{open_next_kp, pass_at, pass_due, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes_flat::{all_over, lemma_all_same};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{pass_cx, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_on_datagram;

verus! {

/// From `a` to `b` the count did not fall, unless the keys were forgotten; and keys forgotten do not come back.
#[verifier::opaque]
pub open spec fn fails_on(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    kept_of(a) ==> {
        &&& kept_of(b)
        &&& installed(a.log, Level::OneRtt) ==> installed(b.log, Level::OneRtt)
        &&& b.kp is Some ==> a.kp is Some || !installed(a.log, Level::OneRtt)
        &&& b.kp is Some || !installed(b.log, Level::OneRtt) ==> rx_failed(a.kp, a.failed_lh) <= rx_failed(b.kp, b.failed_lh)
    }
}

pub proof fn lemma_fails_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        fails_on(a, b),
        fails_on(b, c),
    ensures
        fails_on(a, c),
{
    reveal(fails_on);
}

pub proof fn lemma_fails_glue(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
    ensures
        fails_on(a, b),
{
    reveal(fails_on);
    lemma_worn_glue(a, b);
    reveal(worn_on);
}

// ---- the walk --------------------------------------------------------------------------------------------------------

proof fn lemma_unprotect_at_fails(b: Seq<u8>, kind: PacketKind, dcid: Seq<u8>, scid: Seq<u8>, token: Seq<u8>, o: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        ({
            let u = rfc_unprotect_at_kp(b, kind, dcid, scid, token, o, keys, kp, f, largest, nn, now, pto);
            rx_failed(kp, f) <= rx_failed(u.1, u.2)
        }),
{
    hide(rfc_open_1rtt);
    if let Some(k) = kp {
        let r = rfc_open_1rtt(b, o, k, largest[quic::conn::space_idx(kind)]);
        lemma_next_fails(k, r, nn, now, pto);
    }
}

proof fn lemma_next_fails(a: SpecKeyPhase, r: Option<(u64, Result<Seq<SpecFrame>, u64>, KeySel)>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        a.failed <= kp_rx_next(a, r, nn, now, pto).failed,
{
}

#[verifier::spinoff_prover]
proof fn lemma_walk_fails(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        ({
            let u = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            rx_failed(kp, f) <= rx_failed(u.2, u.3)
        }),
    decreases d.len() - off,
{
    if off < d.len() && !rx_over(kp, f) {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
        assert(rx_failed(kp, f) <= rx_failed(u.1, u.2)) by {
            match rfc_header(b, LOCAL_CID_LEN as nat) {
                Some(SpecHeader::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
                    let k = if ty is Initial { PacketKind::Initial } else { PacketKind::Handshake };
                    lemma_unprotect_at_fails(b.take(packet_end as int), k, dcid, scid, token, pn_offset, keys, kp, f, largest, nn, now, pto);
                },
                Some(SpecHeader::Short { dcid, pn_offset }) => {
                    let e = Seq::<u8>::empty();
                    lemma_unprotect_at_fails(b, PacketKind::OneRtt, dcid, e, e, pn_offset, keys, kp, f, largest, nn, now, pto);
                },
                _ => {},
            }
        }
        let n = walk_step(d.skip(off as int), u.0).1;
        if !(n == 0 || off + n > d.len()) {
            lemma_walk_fails(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
        }
    }
}

pub proof fn lemma_fails_refed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        fails_on(a, b),
{
    lemma_worn_refed(a, b, d, path, now, rand);
    let c = a.h3s.conn;
    let ks = rx_keys(seq![None, None, a.keys[2]], c.v_live(PacketKind::OneRtt));
    lemma_walk_fails(d, 0, ks, a.kp, a.failed_lh, largest3(c), qs_nn(a), now, c.v_pto_spec());
    assert(rx_failed(a.kp, a.failed_lh) <= rx_failed(b.kp, b.failed_lh)) by {
        reveal(h3s_step_refeed_kp);
    }
    super::kp::lemma_rx_moved(d, ks, a.kp, a.failed_lh, largest3(c), qs_nn(a), now, c.v_pto_spec());
    assert(b.kp is Some == a.kp is Some) by {
        reveal(h3s_step_refeed_kp);
    }
    reveal(fails_on);
    reveal(worn_on);
}

/// The close when the limit is passed.
pub proof fn lemma_limit_ends(s1: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        fails_on(s1, s3),
        fails_on(s3, new),
        kept_of(s1),
        rx_over(s1.kp, s1.failed_lh),
        qs_aead_close(s3, s3c, now),
        new.h3s.conn.v_phase_spec() is Open ==> s3c.h3s.conn.v_phase_spec() is Open,
        keyed(new),
    ensures
        !(new.h3s.conn.v_phase_spec() is Open),
{
    if new.h3s.conn.v_phase_spec() is Open {
        reveal(fails_on);
        reveal(keyed);
        assert(new.kp is Some || !installed(new.log, Level::OneRtt));
        assert(rx_over(s3.kp, s3.failed_lh));
        assert(qs_close_due(s3, now));
    }
}

// ---- the passes behind the first walk --------------------------------------------------------------------------------

/// Passes that would run past the integrity limit end with the connection ended, or with the limit passed.
#[verifier::spinoff_prover]
proof fn lemma_passes_past(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        all_over(w, off, kp, f),
    ensures
        n.v_phase_spec() is Open ==> rx_over(kp1, f1),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(pass_at);
    if pass_due(w, m, off, kp, f) {
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            lemma_passes_past(w, m, r.4, r.2, r.3, n, kp1, f1);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_passes_past(w, b, r.4, r.2, r.3, n, kp1, f1);
        }
    }
}

/// The pipeline past the limit (`past_limit`) leaves the connection ended, or the limit passed for the close to come.
#[verifier::spinoff_prover]
proof fn lemma_received_past(s0: SpecQuicServer, s1: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(s0.h3s, s0.keys, s0.kp, s0.failed_lh, qs_nn(s0), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        past_limit(s0, d, now),
    ensures
        s1.h3s.conn.v_phase_spec() is Open ==> rx_over(s1.kp, s1.failed_lh),
{
    hide(rfc_open_datagram_kp);
    hide(conn_step_on_datagram);
    reveal(h3s_step_receive_kp);
    let c = s0.h3s.conn;
    let rx = rx_of_kp(c, s0.keys, s0.kp, s0.failed_lh, qs_nn(s0), d, now);
    let w = pass_cx(c, s0.keys, qs_nn(s0), d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c, rx.0, rx.1, rx.2, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh);
    if let Some(t) = rx.0.reset_tail {
        lemma_tail_quiet(c1, s1.h3s.conn, t, now);
    }
    if !rx_over(rx.1, rx.2) {
        lemma_all_same(cx_of(s0, d, now), w, rx.0.end, rx.1, rx.2);
        lemma_passes_past(w, m, rx.0.end, rx.1, rx.2, c1, s1.kp, s1.failed_lh);
    }
}

/// `lemma_limit_receive`, between its middle states.
#[verifier::spinoff_prover]
proof fn lemma_limit_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        kept_of(old),
        past_limit(old, d, now),
        keyed(new),
    ensures
        !(new.h3s.conn.v_phase_spec() is Open),
{
    if new.h3s.conn.v_phase_spec() is Open {
        lemma_worn_received(old, s1, d, path, now, r.conn);
        assert(kept_of(s1)) by {
            reveal(worn_on);
        }
        lemma_fails_glue(s1, s2);
        if s2b != s2 || s3 != s2 {
            lemma_fails_refed(s2, s2b, d, path, now, r.refeed);
            lemma_fails_glue(s2b, s3);
            lemma_fails_trans(s2, s2b, s3);
            lemma_fails_trans(s1, s2, s3);
            super::kp::lemma_refeed_conn(s2, s2b, qs_nn(s2), d, path, now, r.refeed);
        }
        lemma_fails_glue(s3c, new);
        assert(fails_on(s3, new)) by {
            reveal(fails_on);
            assert(s3c.kp == s3.kp && s3c.log == s3.log && s3c.failed_lh == s3.failed_lh);
        }
        // nothing behind the pipeline reopens the connection
        assert(s1.h3s.conn.v_phase_spec() is Open);
        lemma_received_past(old, s1, d, path, now, r.conn);
        lemma_limit_ends(s1, s3, s3c, new, now);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If the total number of received packets that fail authentication within
//# the connection, across all keys, exceeds the integrity limit for the
//# selected AEAD, the endpoint MUST immediately close the connection with
//# a connection error of type AEAD_LIMIT_REACHED and not process any more
//# packets.
/// The datagram that takes the count past the limit leaves no connection open.
pub proof fn lemma_limit_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        kept_of(old),
        past_limit(old, d, now),
    ensures
        !(new.h3s.conn.v_phase_spec() is Open),
{
    hide(receive_mid_kp);
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_limit_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

} // verus!
