//! A packet that opens under the connection's keys is one that the walk opens: while the connection is open it holds every key of its log that is
//! not discarded (RFC 9001 §4.9), of the 1-RTT ones the generation in use, the next, and the one before until it is dropped (§6.3, §6.5).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_gen::*;
use super::qs_held::*;
use super::qs_keyed::*;
use super::qs_kp::*;
use super::qs_link::*;
use super::qs_rest::{all_in, app_got};
use super::qs_tls::*;
use super::qs_view::*;
use crate::glue::*;
use crate::keys::*;
use quic::aead::{SpecKeyPair, SpecKeys};
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::p4d::*;
use quic::api_spec::pipe_step::{largest3, opens_1rtt};
use quic::cid::LOCAL_CID_LEN;
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
use quic::pipeline::rx_keys;
use quic::reassembly::{rfc_carries, rfc_received};
use tls::flight::Level;
use tls::server::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.4
//# As keys at a given encryption level become available to TLS, TLS
//# indicates to QUIC that reading or writing keys at that encryption
//# level are available.
/// An open connection has installed the keys of both levels that TLS gave with its flight.
#[verifier::opaque]
pub open spec fn keys_given(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open ==> {
        &&& !(v.tls.hs.phase is Failed)
        &&& super::tls_broke::past_hellos(v.tls.hs) ==> installed(v.log, Level::Handshake) && installed(v.log, Level::OneRtt)
    }
}

/// What this module reads of an open connection.
#[verifier::opaque]
pub open spec fn opens_ready(v: SpecQuicServer) -> bool {
    &&& rx_ready(v)
    &&& keyed(v)
    &&& quic::api_spec::crypto_log::spaces_kept(v.h3s.conn)
}

pub proof fn lemma_opens_ready(v: SpecQuicServer)
    requires
        crate::api::qs_inv(v),
        conn_inv(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open,
        ran_ok(v.log, v.tls),
    ensures
        opens_ready(v),
{
    reveal(opens_ready);
    reveal(rx_ready);
}

// ---- a complete handshake took a Handshake packet

/// Handshake bytes TLS was given came in Handshake packets taken.
proof fn lemma_read_got(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: nat)
    requires
        acts_ok(cfg, tp, log),
        n <= log.len(),
        read_of(log.take(n as int), Level::Handshake).len() > 0,
    ensures
        gone(cfg, tp, log, PacketKind::Initial),
    decreases n,
{
    let a = log.take(n as int);
    if n > 0 {
        assert(a.drop_last() =~= log.take(n - 1));
        if read_of(log.take(n - 1), Level::Handshake).len() > 0 {
            lemma_read_got(cfg, tp, log, (n - 1) as nat);
        } else {
            let b = log.take(n - 1);
            assert(may_follow(cfg, tp, b, log[n - 1])) by {
                reveal(acts_ok);
            }
            assert(log[n - 1] is Fed);
            let data = log[n - 1]->data;
            assert(got_crypto(b, PacketKind::Handshake).len() > 0) by {
                reveal(next_ok);
                assert(rfc_carries(got_crypto(b, PacketKind::Handshake), read_of(b, Level::Handshake) + data));
                assert(rfc_received(got_crypto(b, PacketKind::Handshake)).contains_key(0));
            }
            lemma_crypto_got(b);
            let pn = choose|pn: u64| was_got(b, PacketKind::Handshake, pn);
            reveal(was_got);
            let i = choose|i: int| 0 <= i < b.len() && got_is(#[trigger] b[i], PacketKind::Handshake, pn);
            assert(log[i] == b[i]);
            assert(was_got(log, PacketKind::Handshake, pn));
        }
    }
}

proof fn lemma_crypto_got(b: Seq<TlsCall>)
    requires
        got_crypto(b, PacketKind::Handshake).len() > 0,
    ensures
        exists|pn: u64| was_got(b, PacketKind::Handshake, pn),
    decreases b.len(),
{
    if b.len() > 0 {
        let a = b.drop_last();
        lemma_got_push(a, b.last());
        assert(a.push(b.last()) =~= b);
        if got_crypto(a, PacketKind::Handshake).len() > 0 {
            lemma_crypto_got(a);
            let pn = choose|pn: u64| was_got(a, PacketKind::Handshake, pn);
            assert(was_got(b, PacketKind::Handshake, pn));
        } else {
            assert(was_got(b, PacketKind::Handshake, b.last()->Got_p.pn));
        }
    }
}

/// The keys of Initial are gone once the handshake is complete: its Finished came in a Handshake packet.
proof fn lemma_done_gone(v: SpecQuicServer)
    requires
        rx_ready(v),
        v.tls.hs.phase is Complete,
    ensures
        gone(v.tls.cfg, v.tls.tp, v.log, PacketKind::Initial),
{
    reveal(rx_ready);
    reveal(ran_ok);
    let r = choose|r: TlsRun| #[trigger] ran_by(v.log, v.tls, r);
    let a = v.log.take(r.n as int);
    tls::whole_done::lemma_done_read(v.tls.cfg, v.tls.tp, r.s, read_of(a, Level::Initial), read_of(a, Level::Handshake), r.rand, answers(v.log));
    lemma_read_got(v.tls.cfg, v.tls.tp, v.log, r.n);
}

// ---- the spaces and keys held

/// No Handshake packet was taken: none is in the record.
proof fn lemma_none_recorded(v: SpecQuicServer)
    requires
        rx_ready(v),
        !gone(v.tls.cfg, v.tls.tp, v.log, PacketKind::Initial),
    ensures
        v.h3s.conn.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty(),
{
    reveal(rx_ready);
    reveal(taken_same);
    let s = v.h3s.conn.v_recv(PacketKind::Handshake).received_pns();
    assert forall|pn: u64| !s.contains(pn) by {
        if s.contains(pn) {
            assert(was_got(v.log, PacketKind::Handshake, pn));
        }
    }
    assert(s =~= Set::<u64>::empty());
}

/// A space whose keys are not discarded is live.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_live(v: SpecQuicServer, k: PacketKind)
    requires
        opens_ready(v),
        !gone(v.tls.cfg, v.tls.tp, v.log, k),
        k is OneRtt ==> done_at(v.tls.cfg, v.tls.tp, v.log),
    ensures
        v.h3s.conn.v_live(k),
{
    reveal(opens_ready);
    let c = v.h3s.conn;
    lemma_live3(c);
    unfold::lemma_unfold_v_phase_spec(c);
    unfold::lemma_unfold_v_recv(c, PacketKind::Handshake);
    if k is Initial {
        lemma_none_recorded(v);
        if v.tls.hs.phase is Complete {
            lemma_done_gone(v);
        }
    }
    reveal(rx_ready);
    lemma_ran_done(v);
}

/// The generation `g` is one of those tried on a packet numbered `pn`: the one in use, the one before, while it is held and `pn` is below
/// every number of the one in use, and else the next.
pub open spec fn gen_tried(k: SpecKeyPhase, g: nat, pn: u64) -> bool {
    let prev = k.prev_rx is Some && (k.first_rx matches Some(f) ==> pn < f);
    ||| g == k.gen
    ||| prev && g + 1 == k.gen
    ||| !prev && g == k.gen + 1
}

/// The Key Phase bit of a packet under a generation tried selects it.
proof fn lemma_sel_tried(k: SpecKeyPhase, g: nat, pn: u64)
    requires
        kp_inv(k),
        gen_tried(k, g, pn),
    ensures
        gen_sel(k.gen, key_sel(k, g % 2 == 1, pn)) == g,
        key_sel(k, g % 2 == 1, pn) is Prev ==> k.prev_rx is Some,
{
    reveal(kp_history);
}

/// `key` is what the pipeline tries on the packet at `off` of `d`.
#[verifier::opaque]
pub open spec fn tried_at(v: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair) -> bool {
    let (ks, lg) = (rx_keys(v.keys, opens_1rtt(v.h3s.conn)), largest3(v.h3s.conn)[space_idx(k)]);
    &&& ks[space_idx(k)] is Some
    &&& k is OneRtt ==> v.kp is Some
    &&& keys_at(ks, v.kp, d, off, k, lg).rx == key.rx
}

#[verifier::spinoff_prover]
proof fn lemma_tried_long(v: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        opens_ready(v),
        v.h3s.conn.v_live(k),
        !(k is OneRtt),
        key_is(v.log, k, g, key),
    ensures
        tried_at(v, d, off, k, key),
{
    hide(entry_keys);
    hide(rfc_initial_keys);
    reveal(opens_ready);
    reveal(rx_ready);
    reveal(keyed);
    reveal(tried_at);
    if k is Handshake {
        let i = choose|i: int| #[trigger] installs(v.log, i, Level::Handshake) && key == entry_keys(v.log[i]);
        assert(installed(v.log, Level::Handshake)) by {
            reveal(installed);
        }
        reveal(held_ok);
    }
}

/// A 1-RTT key of the log, of a generation tried, is what the key phase selects.
#[verifier::spinoff_prover]
proof fn lemma_gen_key(log: Seq<TlsCall>, keys: Seq<Option<SpecKeyPair>>, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, k: SpecKeyPhase,
    s: (Seq<u8>, Seq<u8>), g: nat, key: SpecKeyPair, sel: KeySel)
    requires
        held_ok(log, keys, cfg, tp),
        gen_at(log, k, s, k.gen),
        key_is(log, PacketKind::OneRtt, g, key),
        gen_sel(k.gen, sel) == g,
        sel is Prev ==> k.prev_rx is Some,
    ensures
        key.rx == sel_keys(k, sel),
        key.rx.hp == k.cur.rx.hp,
{
    hide(gen_keys);
    hide(nth_secret);
    hide(gen_of);
    reveal(gen_at);
    let i = choose|i: int| #[trigger] installs(log, i, Level::OneRtt) && gen_of(log[i], k, s, k.gen);
    let j = choose|j: int| #[trigger] installs(log, j, Level::OneRtt) && key == gen_keys(log[j]->client, log[j]->server, g);
    assert(i == j) by {
        reveal(held_ok);
    }
    lemma_sel_rx(log[i], k, s, k.gen, sel);
}

/// The packet number that the 1-RTT packet at `off` of `d` has under the header protection of `key`, `lg` the largest one opened (RFC 9000 A.3).
pub open spec fn pn_at(d: Seq<u8>, off: nat, key: SpecKeyPair, lg: Option<u64>) -> u64 {
    kp_pn(d.skip(off as int), 1 + LOCAL_CID_LEN as nat, key.rx.hp, lg)
}

/// Connection `q` tries generation `g` of its 1-RTT keys on the packet at `off` of `d`: its Key Phase bit is `g`'s (RFC 9001 §6), and `g` is the generation in
/// use, the next, or the one before it (`gen_tried`).
#[verifier::opaque]
pub open spec fn tries_here(q: SpecQuicServer, d: Seq<u8>, off: nat, g: nat, key: SpecKeyPair, lg: Option<u64>) -> bool {
    &&& kp_bit(d.skip(off as int), 1 + LOCAL_CID_LEN as nat, key.rx.hp) == (g % 2 == 1)
    &&& forall|x: SpecKeyPhase| q.kp == Some(x) ==> #[trigger] gen_tried(x, g, pn_at(d, off, key, lg))
}

#[verifier::spinoff_prover]
proof fn lemma_tried_short(v: SpecQuicServer, d: Seq<u8>, off: nat, g: nat, key: SpecKeyPair)
    requires
        opens_ready(v),
        v.h3s.conn.v_live(PacketKind::OneRtt),
        key_is(v.log, PacketKind::OneRtt, g, key),
        tries_here(v, d, off, g, key, largest3(v.h3s.conn)[2]),
    ensures
        tried_at(v, d, off, PacketKind::OneRtt, key),
{
    hide(gen_keys);
    hide(kp_bit);
    hide(kp_pn);
    hide(sel_keys);
    hide(key_sel);
    reveal(opens_ready);
    reveal(rx_ready);
    let i = choose|i: int| #[trigger] installs(v.log, i, Level::OneRtt) && key == gen_keys(v.log[i]->client, v.log[i]->server, g);
    assert(v.kp is Some) by {
        reveal(installed);
        reveal(keyed);
    }
    let x = v.kp->Some_0;
    let pn = kp_pn(d.skip(off as int), 1 + LOCAL_CID_LEN as nat, key.rx.hp, largest3(v.h3s.conn)[2]);
    assert(gen_tried(x, g, pn) && kp_bit(d.skip(off as int), 1 + LOCAL_CID_LEN as nat, key.rx.hp) == (g % 2 == 1)) by {
        reveal(tries_here);
        assert(gen_tried(x, g, pn_at(d, off, key, largest3(v.h3s.conn)[2])));
    }
    lemma_sel_tried(x, g, pn);
    lemma_gen_key(v.log, v.keys, v.tls.cfg, v.tls.tp, x, v.sec->Some_0, g, key, key_sel(x, g % 2 == 1, pn));
    reveal(tried_at);
}

/// Every key of the log that is not discarded, of a generation tried, is the one the pipeline tries, on a number decoded against the
/// largest taken.
#[verifier::spinoff_prover]
pub proof fn lemma_key_tried(v: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        opens_ready(v),
        key_is(v.log, k, g, key),
        !gone(v.tls.cfg, v.tls.tp, v.log, k),
        k is OneRtt ==> done_at(v.tls.cfg, v.tls.tp, v.log) && tries_here(v, d, off, g, key, largest_got(v.log, k)),
    ensures
        tried_at(v, d, off, k, key),
        largest3(v.h3s.conn)[space_idx(k)] == largest_got(v.log, k),
{
    lemma_kept_live(v, k);
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    lemma_largest(v, k);
    if k is OneRtt {
        lemma_tried_short(v, d, off, g, key);
    } else {
        lemma_tried_long(v, d, off, k, g, key);
    }
}

/// What protection's removal under `key` gives, the pipeline's gives: a packet that opens is one the walk opens (`opens_at`), and so is one in
/// error.
#[verifier::spinoff_prover]
pub proof fn lemma_opens_here(v: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair)
    requires
        tried_at(v, d, off, k, key),
        packet_at(d, off),
        largest3(v.h3s.conn)[space_idx(k)] == largest_got(v.log, k),
        match unprotected_at(d, off, k, key, largest_got(v.log, k)) {
            Ok((Some(p), _)) => p.kind == k,
            Ok((None, _)) => false,
            Err((_, h)) => h.kind == k,
        },
    ensures
        opens_at(d, off, rx_keys(v.keys, opens_1rtt(v.h3s.conn)), v.kp, largest3(v.h3s.conn), k),
        ({
            let (ks, lg) = (rx_keys(v.keys, opens_1rtt(v.h3s.conn)), largest3(v.h3s.conn)[space_idx(k)]);
            unprotected_at(d, off, k, keys_at(ks, v.kp, d, off, k, lg), lg) == unprotected_at(d, off, k, key, largest_got(v.log, k))
        }),
{
    hide(unprotected_at);
    hide(keys_at);
    reveal(tried_at);
    let (ks, lg) = (rx_keys(v.keys, opens_1rtt(v.h3s.conn)), largest3(v.h3s.conn)[space_idx(k)]);
    lemma_unprotected_rx(d, off, k, key, keys_at(ks, v.kp, d, off, k, lg), lg);
}

/// The key of generation `g` that the log installed for a level.
#[verifier::spinoff_prover]
pub proof fn lemma_key_logged(y: Seq<TlsCall>, k: PacketKind, g: nat) -> (key: SpecKeyPair)
    requires
        k is Handshake && g == 0 && installed(y, Level::Handshake) || k is OneRtt && installed(y, Level::OneRtt),
    ensures
        key_is(y, k, g, key),
{
    hide(gen_keys);
    hide(entry_keys);
    reveal(installed);
    if k is Handshake {
        let i = choose|i: int| #[trigger] installs(y, i, Level::Handshake);
        let key = entry_keys(y[i]);
        assert(installs(y, i, Level::Handshake) && key == entry_keys(y[i]));
        key
    } else {
        let i = choose|i: int| #[trigger] installs(y, i, Level::OneRtt);
        let key = gen_keys(y[i]->client, y[i]->server, g);
        assert(installs(y, i, Level::OneRtt) && key == gen_keys(y[i]->client, y[i]->server, g));
        key
    }
}

/// The connection tries a key of its log on the packet at `off` of `d`, and it opens as `p`, or is in error (`bad`) with the header `p`.
#[verifier::opaque]
pub open spec fn tries_it(q: SpecQuicServer, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool) -> bool {
    exists|key: SpecKeyPair| #[trigger] tried_at(q, d, off, p.kind, key) && packet_at(d, off)
        && largest3(q.h3s.conn)[space_idx(p.kind)] == largest_got(q.log, p.kind) && match unprotected_at(d, off, p.kind, key,
        largest_got(q.log, p.kind)) {
        Ok((Some(x), _)) => x == p && !bad,
        Ok((None, _)) => false,
        Err((_, x)) => x == p && bad,
    }
}

/// `lemma_key_tried`, its 1-RTT premise by name.
#[verifier::spinoff_prover]
pub proof fn lemma_named_tried(q: SpecQuicServer, d: Seq<u8>, off: nat, g: nat, key: SpecKeyPair, p: SpecPlain, bad: bool)
    requires
        opens_ready(q),
        key_is(q.log, p.kind, g, key),
        !gone(q.tls.cfg, q.tls.tp, q.log, p.kind),
        p.kind is OneRtt ==> done_at(q.tls.cfg, q.tls.tp, q.log) && tries_here(q, d, off, g, key, largest_got(q.log, p.kind)),
        packet_at(d, off),
        match unprotected_at(d, off, p.kind, key, largest_got(q.log, p.kind)) {
            Ok((Some(x), _)) => x == p && !bad,
            Ok((None, _)) => false,
            Err((_, x)) => x == p && bad,
        },
    ensures
        tries_it(q, d, off, p, bad),
{
    hide(key_is);
    hide(unprotected_at);
    reveal(tries_it);
    lemma_key_tried(q, d, off, p.kind, g, key);
}

/// No key that the log installed, and that is in use, opens the packet at `off` of `d`: none of a discarded space, and of 1-RTT none before the
/// handshake is complete (RFC 9001 §4.9, §5.7); of each, any generation.
#[verifier::opaque]
pub open spec fn shut_at(v: SpecQuicServer, d: Seq<u8>, off: nat) -> bool {
    forall|k: PacketKind, g: nat, key: SpecKeyPair| #[trigger] key_is(v.log, k, g, key) && !gone(v.tls.cfg, v.tls.tp, v.log, k) && (k is OneRtt
        ==> done_at(v.tls.cfg, v.tls.tp, v.log)) ==> unprotected_at(d, off, k, key, largest_got(v.log, k)) matches Ok((None, _))
}

/// One key of them.
#[verifier::spinoff_prover]
proof fn lemma_shut_one(v: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        shut_at(v, d, off),
        key_is(v.log, k, g, key),
        !gone(v.tls.cfg, v.tls.tp, v.log, k),
        k is OneRtt ==> done_at(v.tls.cfg, v.tls.tp, v.log),
    ensures
        unprotected_at(d, off, k, key, largest_got(v.log, k)) matches Ok((None, _)),
{
    reveal(shut_at);
}

// ---- no packet in error ----------------------------------------------------------------------------------------------------

/// The log took a 1-RTT packet numbered `pn` under the keys of generation `g`.
#[verifier::opaque]
pub open spec fn took_app(log: Seq<TlsCall>, pn: u64, g: nat) -> bool {
    exists|i: int| 0 <= i < log.len() && app_got(#[trigger] log[i]) == Some((pn, g))
}

/// No key that the log installed, and that is in use, makes a connection error of the packet at `off` of `d` (RFC 9000 §12.4), and one of 1-RTT
/// opens it only as a number that those keys' generation was taken under before: it may open as a repeated packet, or as an Initial or a Handshake
/// one, or not at all.
#[verifier::opaque]
pub open spec fn errless_at(v: SpecQuicServer, d: Seq<u8>, off: nat) -> bool {
    forall|k: PacketKind, g: nat, key: SpecKeyPair| #[trigger] key_is(v.log, k, g, key) && !gone(v.tls.cfg, v.tls.tp, v.log, k) && (k is OneRtt
        ==> done_at(v.tls.cfg, v.tls.tp, v.log)) ==> (unprotected_at(d, off, k, key, largest_got(v.log, k)) matches Ok((q, _)) && (k is OneRtt
        ==> (q matches Some(p) ==> took_app(v.log, p.pn, g))))
}

/// The walk of an open connection finds no error in such a datagram, and keeps its last 16 bytes (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
pub proof fn lemma_errless_dropped(v: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        all_in(v.kp, v.log),
        !quic::api_spec::p4d_pipe::rx_over(v.kp, v.failed_lh),
        quic::codes::MIN_SHORT_PACKET <= d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        forall|off: nat| packet_at(d, off) ==> #[trigger] errless_at(v, d, off),
    ensures
        ({
            let rx = quic::api_spec::p4d_pipe::rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, qs_nn(v), d, now).0;
            &&& rx.error is None
            &&& rx.reset_tail == Some(d.subrange(d.len() - 16, d.len() as int))
        }),
{
    lemma_errless_clean(v, d, now);
    lemma_tail_kept(v, d, now);
}

proof fn lemma_tail_kept(v: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        !quic::api_spec::p4d_pipe::rx_over(v.kp, v.failed_lh),
        quic::codes::MIN_SHORT_PACKET <= d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        quic::api_spec::p4d_pipe::rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, qs_nn(v), d, now).0.reset_tail == Some(
            d.subrange(d.len() - 16, d.len() as int)),
{
    hide(quic::api_spec::p4d_pipe::open_from_kp);
}

#[verifier::spinoff_prover]
proof fn lemma_errless_clean(v: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        all_in(v.kp, v.log),
        forall|off: nat| packet_at(d, off) ==> #[trigger] errless_at(v, d, off),
    ensures
        quic::api_spec::p4d_pipe::rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, qs_nn(v), d, now).0.error is None,
{
    hide(quic::api_spec::p4d_pipe::rfc_open_datagram_kp);
    hide(refused_at);
    hide(packet_at);
    hide(rx_keys);
    let c = v.h3s.conn;
    let (ks, lg) = (rx_keys(v.keys, opens_1rtt(c)), largest3(c));
    let rx = quic::api_spec::p4d_pipe::rx_of_kp(c, v.keys, v.kp, v.failed_lh, qs_nn(v), d, now).0;
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    assert(v.keys.len() == 3) by {
        reveal(rx_ready);
    }
    assert(ks.len() == 3 && lg.len() == 3) by {
        reveal(rx_keys);
    }
    lemma_walk_opened(d, ks, v.kp, v.failed_lh, lg, qs_nn(v), now, c.v_pto_spec());
    if rx.error is Some {
        let (code, p) = rx.error->0;
        assert(refused_in(d, ks, v.kp, lg, code, p)) by {
            reveal(walk_ok);
        }
        let off = choose|off: nat| refused_at(d, off, ks, v.kp, lg, code, p);
        assert(packet_at(d, off)) by {
            reveal(refused_at);
        }
        assert(errless_at(v, d, off));
        lemma_not_refused(v, d, off, code, p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_not_refused(v: SpecQuicServer, d: Seq<u8>, off: nat, code: u64, p: SpecPlain)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        all_in(v.kp, v.log),
        errless_at(v, d, off),
    ensures
        !refused_at(d, off, rx_keys(v.keys, opens_1rtt(v.h3s.conn)), v.kp, largest3(v.h3s.conn), code, p),
{
    hide(key_is);
    hide(unprotected_at);
    let c = v.h3s.conn;
    let ks = rx_keys(v.keys, opens_1rtt(c));
    let (k, x) = (p.kind, space_idx(p.kind) as int);
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    assert(v.keys.len() == 3) by {
        reveal(rx_ready);
    }
    if ks[x] is Some {
        assert(ks[x] == v.keys[x]);
        let lg = largest3(c)[x];
        let used = keys_at(ks, v.kp, d, off, k, lg);
        if k is OneRtt {
            lemma_app_not_refused(v, d, off);
        } else {
            lemma_held_long(v, k);
            lemma_largest(v, k);
            lemma_one_errless(v, d, off, k, 0, v.keys[x]->Some_0);
        }
    }
}

/// The 1-RTT packet at `off` of such a datagram, under the keys the walk tries: no error of its own, and not refused.
#[verifier::spinoff_prover]
proof fn lemma_app_not_refused(v: SpecQuicServer, d: Seq<u8>, off: nat)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        all_in(v.kp, v.log),
        errless_at(v, d, off),
        rx_keys(v.keys, opens_1rtt(v.h3s.conn))[2] is Some,
    ensures
        v.kp is Some,
        app_tried(v, d, off) matches Ok((q, _)),
        app_tried(v, d, off)->Ok_0.0 matches Some(q) ==> !kp_refused(v.kp->0, sel_at(v.kp->0, d, off, largest3(v.h3s.conn)[2]), q.pn),
{
    hide(app_tried);
    hide(sel_at);
    hide(kp_refused);
    hide(largest3);
    lemma_app_errless(v, d, off);
    let y = v.kp->0;
    let sel = sel_at(y, d, off, largest3(v.h3s.conn)[2]);
    if let Ok((Some(q), _)) = app_tried(v, d, off) {
        lemma_repeat_taken(v, q.pn, sel);
    }
}

/// What protection's removal gives of the 1-RTT packet at `off` of `d` under the keys the walk tries.
spec fn app_tried(v: SpecQuicServer, d: Seq<u8>, off: nat) -> Result<(Option<SpecPlain>, nat), (u64, SpecPlain)> {
    let (k, lg) = (PacketKind::OneRtt, largest3(v.h3s.conn)[2]);
    unprotected_at(d, off, k, keys_at(rx_keys(v.keys, opens_1rtt(v.h3s.conn)), v.kp, d, off, k, lg), lg)
}

#[verifier::spinoff_prover]
proof fn lemma_app_errless(v: SpecQuicServer, d: Seq<u8>, off: nat)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        errless_at(v, d, off),
        rx_keys(v.keys, opens_1rtt(v.h3s.conn))[2] is Some,
    ensures
        v.kp matches Some(y) && kp_inv(y),
        sel_at(v.kp->0, d, off, largest3(v.h3s.conn)[2]) is Prev ==> v.kp->Some_0.prev_rx is Some,
        app_tried(v, d, off) matches Ok((q, _)),
        app_tried(v, d, off)->Ok_0.0 matches Some(q) ==> took_app(v.log, q.pn, gen_sel(v.kp->0.gen, sel_at(v.kp->0, d, off, largest3(v.h3s.conn)[2]))),
{
    hide(key_is);
    hide(unprotected_at);
    hide(rx_keys);
    hide(kp_inv);
    hide(kp_bit);
    hide(kp_pn);
    hide(largest3);
    hide(sel_keys);
    let c = v.h3s.conn;
    let ks = rx_keys(v.keys, opens_1rtt(c));
    let k = PacketKind::OneRtt;
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    assert(v.keys.len() == 3) by {
        reveal(rx_ready);
    }
    assert(ks[2] == v.keys[2]) by {
        reveal(rx_keys);
    }
    assert(v.kp matches Some(y) ==> kp_inv(y)) by {
        reveal(rx_ready);
    }
    let lg = largest3(c)[2];
    let used = keys_at(ks, v.kp, d, off, k, lg);
    assert(c.v_live(k) && v.kp is Some && done_at(v.tls.cfg, v.tls.tp, v.log)) by {
        reveal(rx_keys);
        reveal(rx_ready);
        lemma_ran_done(v);
    }
    lemma_largest(v, k);
    let y = v.kp->0;
    let sel = sel_at(y, d, off, lg);
    let key = lemma_sel_logged(v, sel);
    lemma_not_gone(v, k);
    lemma_one_errless(v, d, off, k, gen_sel(y.gen, sel), key);
    lemma_unprotected_rx(d, off, k, key, used, lg);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# An endpoint that successfully removes protection with old
//# keys when newer keys were used for packets with lower packet numbers
//# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
/// A number that the log took under the keys that open it again is no KEY_UPDATE_ERROR: those keys are not the next ones, and the record was in
/// order with it in (`kp_history`).
#[verifier::spinoff_prover]
proof fn lemma_repeat_taken(v: SpecQuicServer, pn: u64, sel: KeySel)
    requires
        v.kp matches Some(y) && kp_inv(y) && (sel is Prev ==> y.prev_rx is Some),
        all_in(v.kp, v.log),
    ensures
        took_app(v.log, pn, gen_sel(v.kp->0.gen, sel)) ==> !kp_refused(v.kp->0, sel, pn),
{
    let y = v.kp->0;
    let g = gen_sel(y.gen, sel);
    if took_app(v.log, pn, g) {
        reveal(took_app);
        assert(y.rx.contains((pn, g))) by {
            reveal(all_in);
        }
        reveal(kp_history);
        reveal(top_of);
        let i = choose|i: int| 0 <= i < y.rx.len() && y.rx[i] == (pn, g);
        assert(y.rx[i].1 <= y.gen);
        if kp_late(y, sel, pn) {
            let t = match sel {
                KeySel::Cur => y.top_prev,
                KeySel::Next => y.top,
                KeySel::Prev => y.top_older,
            };
            assert(top_of(y.rx, t, g as int));
            let j = choose|j: int| 0 <= j < y.rx.len() && (#[trigger] y.rx[j]).1 < g && y.rx[j].0 == t;
            assert(y.rx[i].0 < y.rx[j].0);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_one_errless(v: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        errless_at(v, d, off),
        key_is(v.log, k, g, key),
        !gone(v.tls.cfg, v.tls.tp, v.log, k),
        k is OneRtt ==> done_at(v.tls.cfg, v.tls.tp, v.log),
    ensures
        unprotected_at(d, off, k, key, largest_got(v.log, k)) matches Ok((q, _)) && (k is OneRtt ==> (q matches Some(p) ==> took_app(v.log, p.pn, g))),
{
    hide(key_is);
    hide(unprotected_at);
    reveal(errless_at);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint detects a potential Stateless Reset using the trailing 16
//# bytes of the UDP datagram.
/// A datagram of which no packet opens, the coalesced ones too: the walk of an open connection opens nothing of it, finds no error, and keeps
/// its last 16 bytes (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
pub proof fn lemma_unopened_dropped(v: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        !quic::api_spec::p4d_pipe::rx_over(v.kp, v.failed_lh),
        quic::codes::MIN_SHORT_PACKET <= d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        forall|off: nat| packet_at(d, off) ==> #[trigger] shut_at(v, d, off),
    ensures
        ({
            let rx = quic::api_spec::p4d_pipe::rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, qs_nn(v), d, now).0;
            &&& rx.packets.len() == 0
            &&& rx.error is None
            &&& rx.reset_tail == Some(d.subrange(d.len() - 16, d.len() as int))
        }),
{
    assert(packet_at(d, 0)) by {
        assert(nth_off(d, 0) == 0);
    }
    assert(shut_at(v, d, 0));
    lemma_shut_step(v, d, 0, v.failed_lh, now);
    assert(d.skip(0) =~= d);
    lemma_shut_walk(v, d, 0, v.kp, v.failed_lh, now);
}

/// The walk from `off` on: nothing. The key phase is the connection's until a short packet, which takes all that is left.
#[verifier::spinoff_prover]
proof fn lemma_shut_walk(v: SpecQuicServer, d: Seq<u8>, off: nat, kp: Option<SpecKeyPhase>, f: nat, now: u64)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        off < d.len() ==> packet_at(d, off) && kp == v.kp,
        forall|off: nat| packet_at(d, off) ==> #[trigger] shut_at(v, d, off),
    ensures
        ({
            let c = v.h3s.conn;
            let r = quic::api_spec::p4d_pipe::open_from_kp(d, off, rx_keys(v.keys, opens_1rtt(c)), kp, f, largest3(c), qs_nn(v), now,
                c.v_pto_spec());
            r.0.len() == 0 && r.1 is None
        }),
    decreases d.len() - off,
{
    let c = v.h3s.conn;
    let (ks, lg, pto) = (rx_keys(v.keys, opens_1rtt(c)), largest3(c), c.v_pto_spec());
    if off < d.len() && !quic::api_spec::p4d_pipe::rx_over(kp, f) {
        assert(shut_at(v, d, off));
        lemma_shut_step(v, d, off, f, now);
        let b = d.skip(off as int);
        let u = quic::api_spec::p4d_pipe::rfc_unprotect_kp(b, ks, kp, f, lg, qs_nn(v), now, pto);
        let n = u.0->Ok_0.1;
        let w = quic::walk_own::walk_own(d, quic::protect::walk_step(b, u.0));
        assert(w == (None::<SpecPlain>, n, None::<(u64, SpecPlain)>));
        if !(n == 0 || off + n > d.len()) {
            lemma_shut_walk(v, d, off + n, u.1, u.2, now);
        }
    }
}

/// One step: a drop, of all that is left or of a long packet, which moves no key phase.
#[verifier::spinoff_prover]
proof fn lemma_shut_step(v: SpecQuicServer, d: Seq<u8>, off: nat, f: nat, now: u64)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        packet_at(d, off),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        shut_at(v, d, off),
    ensures
        ({
            let c = v.h3s.conn;
            let u = quic::api_spec::p4d_pipe::rfc_unprotect_kp(d.skip(off as int), rx_keys(v.keys, opens_1rtt(c)), v.kp, f, largest3(c), qs_nn(v),
                now, c.v_pto_spec());
            &&& u.0 matches Ok((None, n))
            &&& off + u.0->Ok_0.1 < d.len() && u.0->Ok_0.1 > 0 ==> u.1 == v.kp && packet_at(d, off + u.0->Ok_0.1)
        }),
{
    hide(rfc_open_1rtt);
    hide(quic::protect::rfc_open);
    let c = v.h3s.conn;
    let ks = rx_keys(v.keys, opens_1rtt(c));
    let b = d.skip(off as int);
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    assert(v.keys.len() == 3) by {
        reveal(rx_ready);
    }
    match quic::header::rfc_header(b, LOCAL_CID_LEN as nat) {
        Some(quic::header::SpecHeader::Long { ty, pn_offset, packet_end, .. }) => {
            let k = if ty is Initial { PacketKind::Initial } else { PacketKind::Handshake };
            if !(ty is ZeroRtt) && ks[space_idx(k)] is Some && !(packet_end < pn_offset + 20 || quic::protect::pn_exhausted(largest3(c)[space_idx(k)])) {
                lemma_long_shut(v, d, off, k);
            }
            if off + packet_end < d.len() && packet_end > 0 {
                lemma_after(d, off, packet_end);
            }
        },
        Some(quic::header::SpecHeader::Short { pn_offset, .. }) => {
            if ks[2] is Some && !(b.len() < pn_offset + 20 || quic::protect::pn_exhausted(largest3(c)[2])) {
                lemma_short_shut(v, d, off, pn_offset);
            }
        },
        _ => {},
    }
}

proof fn lemma_after(d: Seq<u8>, off: nat, n: nat)
    requires
        packet_at(d, off),
        quic::header::rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(quic::header::SpecHeader::Long { packet_end, .. })
            && packet_end == n,
        n > 0,
        off + n < d.len(),
    ensures
        packet_at(d, off + n),
{
    let m = choose|m: nat| #[trigger] nth_off(d, m) == off;
    assert(nth_off(d, m + 1) == packet_after(d, off));
}

/// The Initial or Handshake key held is one of the log, of a space not discarded.
#[verifier::spinoff_prover]
proof fn lemma_held_long(v: SpecQuicServer, k: PacketKind)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        !(k is OneRtt),
        v.keys[space_idx(k) as int] is Some,
    ensures
        v.h3s.conn.v_live(k),
        key_is(v.log, k, 0, v.keys[space_idx(k) as int]->Some_0),
        !gone(v.tls.cfg, v.tls.tp, v.log, k),
{
    hide(rfc_initial_keys);
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    reveal(rx_ready);
    if k is Initial {
        reveal(taken_same);
        if gone(v.tls.cfg, v.tls.tp, v.log, k) {
            let pn = choose|pn: u64| was_got(v.log, PacketKind::Handshake, pn);
            assert(v.h3s.conn.v_recv(PacketKind::Handshake).received_pns().contains(pn));
        }
    } else {
        reveal(held_ok);
        lemma_ran_done(v);
    }
}

/// The long packet at `off` does not open under the key held for its space.
#[verifier::spinoff_prover]
proof fn lemma_long_shut(v: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        shut_at(v, d, off),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        off < d.len(),
        !(k is OneRtt),
        v.keys[space_idx(k) as int] is Some,
        quic::header::rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(quic::header::SpecHeader::Long { ty, pn_offset, packet_end, .. })
            && !(ty is ZeroRtt) && (ty is Initial <==> k is Initial) && packet_end >= pn_offset + 20,
        !quic::protect::pn_exhausted(largest3(v.h3s.conn)[space_idx(k) as int]),
    ensures
        ({
            let h = quic::header::rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat)->Some_0;
            quic::protect::rfc_open(d.skip(off as int).take(h->Long_packet_end as int), k, h->Long_pn_offset, v.keys[space_idx(k) as int]->Some_0.rx,
                largest3(v.h3s.conn)[space_idx(k) as int]) is None
        }),
{
    hide(key_is);
    hide(unprotected_at);
    hide(quic::protect::rfc_open);
    hide(quic::header::rfc_header);
    let key = v.keys[space_idx(k) as int]->Some_0;
    lemma_held_long(v, k);
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    lemma_largest(v, k);
    let lg = largest_got(v.log, k);
    lemma_shut_one(v, d, off, k, 0, key);
    lemma_long_none(d, off, k, key, lg);
}

/// A long packet that protection's removal under `key` drops does not open under its receive half.
#[verifier::spinoff_prover]
proof fn lemma_long_none(d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair, lg: Option<u64>)
    requires
        !(k is OneRtt),
        quic::header::rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(quic::header::SpecHeader::Long { ty, pn_offset, packet_end, .. })
            && !(ty is ZeroRtt) && (ty is Initial <==> k is Initial) && packet_end >= pn_offset + 20,
        off < d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        !quic::protect::pn_exhausted(lg),
        unprotected_at(d, off, k, key, lg) matches Ok((None, _)),
    ensures
        ({
            let h = quic::header::rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat)->Some_0;
            quic::protect::rfc_open(d.skip(off as int).take(h->Long_packet_end as int), k, h->Long_pn_offset, key.rx, lg) is None
        }),
{
    hide(quic::protect::rfc_open);
    let b = d.skip(off as int);
    assert(quic::header::rfc_header(b, LOCAL_CID_LEN as nat)->Some_0->Long_packet_end <= b.len());
}

/// Once the 1-RTT keys are used, the key phase's choice of them opens nothing of the short packet at `off`.
#[verifier::spinoff_prover]
proof fn lemma_short_shut(v: SpecQuicServer, d: Seq<u8>, off: nat, o: nat)
    requires
        opens_ready(v),
        shut_at(v, d, off),
        off < d.len(),
        rx_keys(v.keys, opens_1rtt(v.h3s.conn))[2] is Some,
        quic::header::rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(quic::header::SpecHeader::Short { pn_offset, .. })
            && pn_offset == o,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        d.len() - off >= o + 20,
        !quic::protect::pn_exhausted(largest3(v.h3s.conn)[2]),
    ensures
        v.kp is Some,
        rfc_open_1rtt(d.skip(off as int), o, v.kp->Some_0, largest3(v.h3s.conn)[2]) is None,
{
    hide(key_is);
    hide(unprotected_at);
    hide(quic::protect::rfc_open);
    let c = v.h3s.conn;
    let b = d.skip(off as int);
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    assert(c.v_live(PacketKind::OneRtt) && v.kp is Some && done_at(v.tls.cfg, v.tls.tp, v.log)) by {
        reveal(rx_ready);
        lemma_ran_done(v);
    }
    // The 1-RTT keys are used only on an open connection whose handshake is complete, and there is a key phase with them.
    let x = v.kp->0;
    let lg = largest3(c)[2];
    assert(lg == largest_got(v.log, PacketKind::OneRtt)) by {
        lemma_largest(v, PacketKind::OneRtt);
    }
    let sel = key_sel(x, kp_bit(b, o, x.cur.rx.hp), kp_pn(b, o, x.cur.rx.hp, lg));
    let key = lemma_sel_logged(v, sel);
    lemma_shut_one(v, d, off, PacketKind::OneRtt, gen_sel(x.gen, sel), key);
    lemma_short_none(d, off, o, key, lg);
}

/// What the key phase selects is a key of the log.
#[verifier::spinoff_prover]
proof fn lemma_sel_logged(v: SpecQuicServer, sel: KeySel) -> (key: SpecKeyPair)
    requires
        rx_ready(v),
        v.kp is Some,
        sel is Prev ==> v.kp->Some_0.prev_rx is Some,
    ensures
        key_is(v.log, PacketKind::OneRtt, gen_sel(v.kp->Some_0.gen, sel), key),
        key.rx == sel_keys(v.kp->Some_0, sel),
{
    hide(key_is);
    reveal(rx_ready);
    let x = v.kp->0;
    let g = gen_sel(x.gen, sel);
    assert(gen_at(v.log, x, v.sec->Some_0, x.gen));
    lemma_gen_installed(v.log, x, v.sec->Some_0, x.gen);
    let key = lemma_key_logged(v.log, PacketKind::OneRtt, g);
    lemma_gen_key(v.log, v.keys, v.tls.cfg, v.tls.tp, x, v.sec->Some_0, g, key, sel);
    key
}

/// A short packet that protection's removal under `key` drops does not open under its receive half.
proof fn lemma_short_none(d: Seq<u8>, off: nat, o: nat, key: SpecKeyPair, lg: Option<u64>)
    requires
        quic::header::rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(quic::header::SpecHeader::Short { pn_offset, .. })
            && pn_offset == o,
        off < d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        d.len() - off >= o + 20,
        !quic::protect::pn_exhausted(lg),
        unprotected_at(d, off, PacketKind::OneRtt, key, lg) matches Ok((None, _)),
    ensures
        quic::protect::rfc_open(d.skip(off as int), PacketKind::OneRtt, o, key.rx, lg) is None,
{
    hide(quic::protect::rfc_open);
}

proof fn lemma_gen_installed(log: Seq<TlsCall>, k: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), g: nat)
    requires
        gen_at(log, k, s, g),
    ensures
        installed(log, Level::OneRtt),
{
    hide(gen_of);
    reveal(gen_at);
    reveal(installed);
}

} // verus!
