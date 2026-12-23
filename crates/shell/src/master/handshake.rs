//! C. The handshake: TLS 1.3's state and secrets are functions of the CRYPTO bytes received (`tls_ok`, `keys_of`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, token_check};
#[allow(unused_imports)]
use quic::api_spec::p10a::Token;
#[allow(unused_imports)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[allow(unused_imports)]
use quic::tp::SpecTp;
#[cfg(verus_keep_ghost)]
use quictls::keys::{rfc_initial_keys, rfc_next_keys, rfc_next_secret, rfc_packet_keys};
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]
use tls::server::spec_on_crypto;
#[allow(unused_imports)]
use tls::server::{SpecPhase, SpecServerHs};

verus! {

/// The random bytes of `h[r]` that TLS uses.
pub open spec fn tls_rand(h: Seq<Ev>, r: int) -> Seq<u8> {
    match h[r] {
        Ev::Rand { bytes } => crate::io::rand_of(bytes).tls,
        _ => Seq::empty(),
    }
}

/// A server that has read nothing.
pub open spec fn tls_new() -> SpecServerHs {
    SpecServerHs {
        phase: SpecPhase::Start,
        initial: Seq::empty(),
        handshake: Seq::empty(),
        transcript: Seq::empty(),
        ch1: None,
        ch1_exts: Seq::empty(),
        client_vd: tls::schedule::zeros32(),
        err: 0,
    }
}

/// RFC 8446's server (`spec_on_crypto`) run over the bytes handed to it: its state, all it has put out (messages,
/// secrets, the client's transport parameters), and the alert that stopped it, if one did.
pub open spec fn tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (SpecServerHs, Seq<SpecTlsEvent>, Option<u64>)
    decreases a.len(),
{
    if a.len() == 0 {
        (tls_new(), Seq::empty(), None)
    } else {
        let (s, ev, stop) = tls(h, cfg, l, a.drop_last());
        match a.last() {
            Act::Tls { level, data, rand } if stop is None => match spec_on_crypto(
                cfg.chains,
                l.tp,
                s,
                level,
                data,
                tls_rand(h, rand),
            ) {
                (s2, Ok(e)) => (s2, ev + e, None),
                (s2, Err(c)) => (s2, ev, Some(c)),
            },
            _ => (s, ev, stop),
        }
    }
}

pub open spec fn level_of(k: PacketKind) -> Level {
    match k {
        PacketKind::Initial => Level::Initial,
        PacketKind::Handshake => Level::Handshake,
        PacketKind::OneRtt => Level::OneRtt,
    }
}

/// The handshake is complete, and on a server confirmed (RFC 9001 §4.1.1, §4.1.2).
pub open spec fn hs_complete(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    tls(h, cfg, l, a).0.phase is Complete
}

/// The traffic secrets TLS put out for `lv`: the client's and the server's.
pub open spec fn secrets(ev: Seq<SpecTlsEvent>, lv: Level) -> Option<(Seq<u8>, Seq<u8>)>
    decreases ev.len(),
{
    if ev.len() == 0 {
        None
    } else {
        match ev.last() {
            SpecTlsEvent::Secrets { level, client, server } if level == lv => Some((client, server)),
            _ => secrets(ev.drop_last(), lv),
        }
    }
}

/// The handshake messages TLS put out for `lv`, in order.
pub open spec fn tls_messages(ev: Seq<SpecTlsEvent>, lv: Level) -> Seq<u8>
    decreases ev.len(),
{
    if ev.len() == 0 {
        Seq::empty()
    } else {
        tls_messages(ev.drop_last(), lv) + match ev.last() {
            SpecTlsEvent::Send { level, data } if level == lv => data,
            _ => Seq::empty(),
        }
    }
}

/// The client's transport parameters extension.
pub open spec fn peer_params(ev: Seq<SpecTlsEvent>) -> Option<Seq<u8>>
    decreases ev.len(),
{
    if ev.len() == 0 {
        None
    } else {
        match ev.last() {
            SpecTlsEvent::PeerParams(b) => Some(b),
            _ => peer_params(ev.drop_last()),
        }
    }
}

/// The secret after `g` key updates (RFC 9001 §6.1).
pub open spec fn nth_secret(s: Seq<u8>, g: nat) -> Seq<u8>
    decreases g,
{
    if g == 0 {
        s
    } else {
        rfc_next_secret(nth_secret(s, (g - 1) as nat))
    }
}

/// The keys of kind `k` at key generation `g` (RFC 9001 §5.1, §5.2, §6.1), once the handshake has given them: `rx` opens what the client
/// sends, `tx` protects what we send.
pub open spec fn keys_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, g: nat) -> Option<SpecKeyPair> {
    let ev = tls(h, cfg, l, a).1;
    match k {
        PacketKind::Initial => if g == 0 {
            Some(rfc_initial_keys(l.odcid))
        } else {
            None
        },
        PacketKind::Handshake => match secrets(ev, Level::Handshake) {
            Some((c, s)) if g == 0 => Some(SpecKeyPair { rx: rfc_packet_keys(c), tx: rfc_packet_keys(s) }),
            _ => None,
        },
        PacketKind::OneRtt => match secrets(ev, Level::OneRtt) {
            Some((c, s)) => Some(
                SpecKeyPair {
                    rx: rfc_next_keys(nth_secret(c, g), rfc_packet_keys(c).hp),
                    tx: rfc_next_keys(nth_secret(s, g), rfc_packet_keys(s).hp),
                },
            ),
            None => None,
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
//# An endpoint MUST discard its Handshake keys when the TLS handshake is
//# confirmed (Section 4.1.2).
pub open spec fn discarded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    match k {
        PacketKind::Initial => exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. }
            && p.kind is Handshake),
        PacketKind::Handshake => hs_complete(h, cfg, l, a),
        PacketKind::OneRtt => false,
    }
}

/// How many CRYPTO bytes of `lv` TLS has been handed.
pub open spec fn tls_fed(a: Seq<Act>, lv: Level) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        tls_fed(a.drop_last(), lv) + match a.last() {
            Act::Tls { level, data, .. } if level == lv => data.len(),
            _ => 0,
        }
    }
}

pub open spec fn kind_at(lv: Level) -> PacketKind {
    match lv {
        Level::Initial => PacketKind::Initial,
        Level::Handshake => PacketKind::Handshake,
        Level::OneRtt => PacketKind::OneRtt,
    }
}

/// TLS is handed exactly the CRYPTO bytes received at a level, in order, each once, and fresh random bytes drawn
/// already.
pub open spec fn tls_ok(h: Seq<Ev>, a: Seq<Act>, lv: Level, data: Seq<u8>, r: int) -> bool {
    let b = in_order_of(crypto_chunks(frames_in(h, a), kind_at(lv)));
    let n = tls_fed(a, lv);
    // a turn's draw, not boot's (`drawn_at`)
    &&& 0 <= r < h.len() && h[r] is Rand && tick_of(h, r) > 0
    &&& data.len() > 0 && n + data.len() <= b.len()
    &&& data == b.subrange(n as int, (n + data.len()) as int)
}

/// What the token in the client Initial `h[at]` is to us (RFC 9000 §8.1.2).
pub open spec fn token_in(h: Seq<Ev>, cfg: SpecConfig, at: int) -> Token<Seq<u8>> {
    match initial_of(ev_data(h[at])) {
        Some((_, _, tok)) => token_check(cfg.retry_key, tok, ev_peer(h[at]).b@, ev_now(h[at])),
        None => Token::NotOurs,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# The values provided by a peer for these transport parameters MUST
//# match the values that an endpoint used in the Destination and Source
//# Connection ID fields of Initial packets that it sent (and received,
//# for servers).
/// The parameters TLS sends are the configuration's, with this connection's IDs (RFC 9000 §7.3): after a Retry, the ID
/// the client chose first (its token carries it) and the ID the Retry gave it.
pub open spec fn tp_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, scid: Seq<u8>) -> bool {
    rfc_transport_params(l.tp, false) matches Ok(t) && {
        &&& match token_in(h, cfg, born(l)) {
            Token::Valid(o) => t.original_destination_connection_id == Some(o) && t.retry_source_connection_id == Some(l.odcid),
            _ => t.original_destination_connection_id == Some(l.odcid) && t.retry_source_connection_id is None,
        }
        &&& t.initial_source_connection_id == Some(scid)
        &&& t == SpecTp {
            original_destination_connection_id: t.original_destination_connection_id,
            retry_source_connection_id: t.retry_source_connection_id,
            initial_source_connection_id: t.initial_source_connection_id,
            stateless_reset_token: t.stateless_reset_token,
            ..cfg.params@
        }
    }
}

} // verus!
