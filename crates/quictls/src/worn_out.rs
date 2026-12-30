//! What AEAD_LIMIT_REACHED is for (RFC 9001 §6.6), over the server's calls: how many packets a call adds to those that failed
//! authentication, and to those sealed under the key in use. Each packet of a datagram fails, is opened, or had no keys; its 1-RTT packets
//! are tried again when the handshake completes, if they had none, so that each packet that came is counted once (`reach`). A connection
//! closes with that code only if more failed than the integrity limit, or a key had sealed all it may and no update was possible
//! (`aead_cause`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::qsg::rans::*;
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
use quic::api_spec::opened::packet_after;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::opens_1rtt;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{accept_cx, accept_datagram_step, pass_cx, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{first_ok, lemma_first_pass, lemma_open_next, lemma_pass_moved, lemma_passes_ended, lemma_passes_moved, open_next_kp, pass_at, pass_due, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::opened::packet_at;
#[cfg(verus_keep_ghost)]
use crate::keys_run::kp_grown;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
#[allow(unused_imports)]
use quic::aead::MAX_UDP_PAYLOAD;
#[allow(unused_imports)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_sealed::has_one_rtt;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_rest::{all_in, app_got};
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::header::*;

verus! {

/// The packets of the datagram `d` from `off` on.
pub open spec fn pkts_from(d: Seq<u8>, off: nat) -> nat
    decreases d.len() - off,
{
    if off >= d.len() {
        0
    } else if packet_after(d, off) <= off {
        1
    } else {
        1 + pkts_from(d, packet_after(d, off))
    }
}

/// The packet at `off` has a short header: it is a 1-RTT packet.
pub open spec fn is_short(d: Seq<u8>, off: nat) -> bool {
    rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) is Some && rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat)->Some_0 is Short
}

/// Those with a short header among them.
pub open spec fn shorts_from(d: Seq<u8>, off: nat) -> nat
    decreases d.len() - off,
{
    let one = if is_short(d, off) { 1nat } else { 0 };
    if off >= d.len() {
        0
    } else if packet_after(d, off) <= off {
        one
    } else {
        one + shorts_from(d, packet_after(d, off))
    }
}

pub proof fn lemma_shorts_few(d: Seq<u8>, off: nat)
    ensures
        shorts_from(d, off) <= pkts_from(d, off),
    decreases d.len() - off,
{
    if off < d.len() && packet_after(d, off) > off {
        lemma_shorts_few(d, packet_after(d, off));
    }
}

/// The packets that `v` counts as failed.
pub open spec fn fails(v: SpecQuicServer) -> nat {
    rx_failed(v.kp, v.failed_lh)
}

/// Those, and the packets taken.
pub open spec fn tried(v: SpecQuicServer) -> nat {
    fails(v) + got_pkts(v.log).len()
}

/// The 1-RTT packets of the datagram kept until the handshake completes: they had no keys yet.
pub open spec fn held_pkts(v: SpecQuicServer) -> nat {
    match v.stash {
        Some(s) => shorts_from(s.0, 0),
        None => 0,
    }
}

/// The packets that failed, were taken, or still may.
pub open spec fn reach(v: SpecQuicServer) -> nat {
    tried(v) + held_pkts(v)
}

pub open spec fn is_open(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open
}

/// `b` counts no packet sealed that `a` did not.
pub open spec fn seals_none(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>) -> bool {
    b matches Some(y) ==> match a {
        Some(x) => y.gen == x.gen && y.sent == x.sent && y.first_tx == x.first_tx || y.sent == 0,
        None => y.sent == 0,
    }
}

/// `b` is in the key phase that `a` is in, or in none.
pub open spec fn same_gen(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>) -> bool {
    b matches Some(y) ==> (a matches Some(x) && y.gen == x.gen && (x.first_tx is Some ==> y.first_tx == x.first_tx))
}

/// A connection that has ended calls TLS no more, takes no packet, and stays in its key phase.
pub open spec fn over_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    !is_open(a) ==> !is_open(b) && b.log == a.log && b.tls == a.tls && same_gen(a.kp, b.kp)
}

/// From `a` to `b` at most `n` packets more failed or were taken, and none was sealed; and a connection that has ended stays in its key phase.
#[verifier::opaque]
pub open spec fn spent(a: SpecQuicServer, b: SpecQuicServer, n: nat) -> bool {
    &&& is_open(b) ==> is_open(a) && tried(b) <= tried(a) + n
    &&& seals_none(a.kp, b.kp)
    &&& all_in(a.kp, a.log) ==> all_in(b.kp, b.log)
    &&& over_kept(a, b)
}

/// Every 1-RTT packet taken was under keys of a phase before `g`.
pub open spec fn gots_before(log: Seq<TlsCall>, g: nat) -> bool {
    forall|i: int| 0 <= i < log.len() ==> (app_got(#[trigger] log[i]) matches Some(x) ==> x.1 < g)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a key update prior to having confirmed
//# the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// No update of the key phase `g`, whose first packet sent is `f`, is possible, by the log (`gen_out`).
pub open spec fn stuck_by(log: Seq<TlsCall>, done: bool, g: nat, f: Option<u64>) -> bool {
    ||| !done
    ||| g >= 1 && gots_before(log, g)
    ||| f is None
    ||| f matches Some(n) && acks_before(log, n)
}

/// The key phase of `old` had sealed all it may, and by `new`'s log no update was possible.
pub open spec fn gen_cause(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    &&& old.kp matches Some(x) && x.sent >= ku_close_at() && stuck_by(new.log, new.tls.hs.phase is Complete, x.gen, x.first_tx)
    &&& same_gen(old.kp, new.kp)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If a key update is not possible or
//# integrity limits are reached, the endpoint MUST stop using the
//# connection and only send stateless resets in response to receiving
//# packets.
/// What a call from `old` to `new` that took a datagram of `n` packets, or none, closes with AEAD_LIMIT_REACHED for.
pub open spec fn aead_cause(old: SpecQuicServer, new: SpecQuicServer, n: nat) -> bool {
    ||| reach(old) + n > integ_limit() + got_pkts(new.log).len()
    ||| gen_cause(old, new)
}

/// So, if the key phase's record has the packets that the log took.
pub open spec fn due_cause(old: SpecQuicServer, new: SpecQuicServer, n: nat) -> bool {
    all_in(old.kp, old.log) ==> aead_cause(old, new, n)
}

/// `due_cause` of a transmit, whose packets would have been sealed in the key phase of `v`: that is `old`'s where it had sealed all it may.
pub open spec fn tx_cause(old: SpecQuicServer, v: SpecQuicServer, new: SpecQuicServer) -> bool {
    all_in(old.kp, old.log) ==> reach(old) > integ_limit() + got_pkts(new.log).len() || gen_cause(old, new) && v.kp == old.kp
}

pub proof fn lemma_spent_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, n: nat, m: nat)
    requires
        spent(a, b, n),
        spent(b, c, m),
    ensures
        spent(a, c, n + m),
{
    reveal(spent);
}

proof fn lemma_spent_glue(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
        !is_open(a) ==> b.log == a.log && b.tls == a.tls,
    ensures
        spent(a, b, 0),
{
    crate::pkts_run::lemma_no_rx_pkts(a.log, b.log);
    if all_in(a.kp, a.log) {
        crate::rest_run::lemma_in_glue(a, b);
    }
    assert(a.kp is None && b.kp is Some ==> installed(b.log, Level::OneRtt) && !installed(a.log, Level::OneRtt)) by {
        reveal(one_rtt_from);
        reveal(installed);
    }
    reveal(spent);
}

/// `a` closes for the limits or not.
proof fn lemma_spent_close(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_aead_close(a, b, now),
    ensures
        spent(a, b, 0),
{
    reveal(spent);
    lemma_aead_shuts(a, b, now);
}

proof fn lemma_aead_shuts(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_aead_close(a, b, now),
    ensures
        is_open(b) ==> is_open(a),
        b.kp == a.kp && b.log == a.log && b.tls == a.tls && b.failed_lh == a.failed_lh && b.stash == a.stash,
{
}

/// The reason of a connection that is due to close at `b`, by `a` before it, and `c` after it.
proof fn lemma_due_cause(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, n: nat, m: nat, now: u64)
    requires
        spent(a, b, n),
        is_open(b),
        qs_close_due(b, now),
        gen_told(b, now),
        n <= held_pkts(a) + m,
        c.log == b.log && c.tls == b.tls,
        same_gen(b.kp, c.kp),
    ensures
        due_cause(a, c, m),
{
    reveal(spent);
    if all_in(a.kp, a.log) && !rx_over(b.kp, b.failed_lh) {
        let k = b.kp->Some_0;
        assert(gen_out(b.log, b.tls.hs.phase is Complete, k)) by {
            reveal(gen_told);
        }
        assert(all_in(b.kp, b.log));
        if gen_unmet(k) {
            assert(gots_before(b.log, k.gen)) by {
                reveal(all_in);
            }
        }
        assert(gen_cause(a, c));
    }
}

/// One packet: it fails, is opened, or neither; and one without keys is neither.
#[verifier::spinoff_prover]
proof fn lemma_one_fails(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        off < d.len() <= MAX_UDP_PAYLOAD,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            let one = if u.0 matches Ok((Some(_), _)) { 1nat } else { 0 };
            &&& rx_failed(u.1, u.2) + one <= rx_failed(kp, f) + 1
            &&& keys[2] is None && is_short(d, off) ==> rx_failed(u.1, u.2) + one == rx_failed(kp, f)
            &&& keys[0] is None && keys[1] is None && !is_short(d, off) ==> rx_failed(u.1, u.2) + one == rx_failed(kp, f)
            &&& keys[2] is None ==> u.1 == kp
            &&& seals_none(kp, u.1)
            &&& u.1 is Some ==> kp is Some
            &&& off + walk_step(d.skip(off as int), u.0).1 == packet_after(d, off)
        }),
{
    hide(rfc_open);
    hide(kp_bit);
    hide(kp_pn);
    hide(kp_refused);
    lemma_header_bounds(d.skip(off as int));
}

/// What the walk from `off` on may count: every packet, but one for which there are no keys.
pub open spec fn walk_most(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>) -> nat {
    if keys[2] is None && keys[0] is None && keys[1] is None {
        0
    } else if keys[2] is None {
        (pkts_from(d, off) - shorts_from(d, off)) as nat
    } else if keys[0] is None && keys[1] is None {
        shorts_from(d, off)
    } else {
        pkts_from(d, off)
    }
}

/// Whether there are keys for the packet at `off`: only then may it count.
spec fn counted(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>) -> bool {
    if is_short(d, off) { keys[2] is Some } else { keys[0] is Some || keys[1] is Some }
}

/// `walk_most`, one packet at a time.
#[verifier::spinoff_prover]
proof fn lemma_most_step(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>)
    requires
        off < d.len(),
    ensures
        walk_most(d, off, keys) == (if counted(d, off, keys) { 1nat } else { 0 }) + walk_most(d, if packet_after(d, off) > off {
            packet_after(d, off)
        } else {
            d.len()
        }, keys),
        walk_most(d, d.len(), keys) == 0,
{
    lemma_shorts_few(d, off);
    let next = if packet_after(d, off) > off { packet_after(d, off) } else { d.len() };
    lemma_shorts_few(d, next);
    assert(pkts_from(d, d.len()) == 0 && shorts_from(d, d.len()) == 0);
    assert(pkts_from(d, off) == 1 + pkts_from(d, next));
    assert(shorts_from(d, off) == (if is_short(d, off) { 1nat } else { 0 }) + shorts_from(d, next));
}

/// The walk from `off` on: at most the packets it walked over failed or were opened.
#[verifier::spinoff_prover]
proof fn lemma_walk_fails(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        ({
            let r = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            &&& rx_failed(r.2, r.3) + r.0.len() + walk_most(d, r.4, keys) <= rx_failed(kp, f) + walk_most(d, off, keys)
            &&& keys[2] is None ==> r.2 == kp
            &&& seals_none(kp, r.2)
            &&& r.2 is Some ==> kp is Some
        }),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(packet_after);
    hide(is_short);
    hide(walk_most);
    assert(pkts_from(d, d.len()) == 0 && shorts_from(d, d.len()) == 0);
    assert(walk_most(d, d.len(), keys) == 0) by {
        reveal(walk_most);
    }
    if off < d.len() && !rx_over(kp, f) {
        lemma_one_fails(d, off, keys, kp, f, largest, nn, now, pto);
        lemma_most_step(d, off, keys);
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        let n = walk_step(d.skip(off as int), u.0).1;
        if n > 0 && off + n <= d.len() {
            lemma_walk_fails(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
        }
    }
}

proof fn lemma_dgram_fails(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair,
    now: u64, pto: u64)
    ensures
        ({
            let o = rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto);
            &&& rx_failed(o.1, o.2) + o.0.packets.len() + walk_most(d, o.0.end, keys) <= rx_failed(kp, f) + walk_most(d, 0, keys)
            &&& keys[2] is None ==> o.1 == kp
            &&& seals_none(kp, o.1)
        }),
{
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_walk_fails(d, 0, keys, kp, f, largest, nn, now, pto);
    } else {
        lemma_most_step(d, 0, keys);
    }
}

proof fn lemma_marked_few(path: PathId, now: u64, sent: nat, ps: Seq<quic::datagram::SpecPlain>, took: Seq<bool>)
    ensures
        quic::rfc_conn::marked_pkts(path, now, sent, ps, took).len() <= took.len(),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked_few(path, now, sent, ps, took.drop_last());
    }
}

/// The connection processes no more packets than it is given.
proof fn lemma_taken_few(c: SpecConn, n: SpecConn, path: PathId, len: usize, ps: Seq<quic::datagram::SpecPlain>,
    e: Option<(u64, quic::datagram::SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(c, n, path, len, ps, e, now, rand),
    ensures
        n.rx_log.len() <= c.rx_log.len() + ps.len(),
{
    let took = crate::qsg::logrx::lemma_rx_took(c, n, path, len, ps, e, now, rand);
    lemma_marked_few(path, quic::rfc_conn::rx_time(c, now), c.out_log.len(), ps, took);
}

/// One pass processes no more packets than it is given.
proof fn lemma_taken_more(c: SpecConn, n: SpecConn, path: PathId, len: usize, ps: Seq<quic::datagram::SpecPlain>,
    e: Option<(u64, quic::datagram::SpecPlain)>, now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(c, n, path, len, ps, e, now, rand, first),
    ensures
        n.rx_log.len() <= c.rx_log.len() + ps.len(),
{
    let took = quic::api_spec::passes::lemma_pass_took(c, n, path, len, ps, e, now, rand, first);
    reveal(quic::rfc_conn::conn_took_logged);
    lemma_marked_few(path, quic::rfc_conn::rx_time(c, now), c.out_log.len(), ps, took);
}

/// The packet that ends the datagram moves the key phase as the walk over it alone does.
proof fn lemma_last_kp(d: Seq<u8>, off: nat, w: PassCx, kp: Option<SpecKeyPhase>, f: nat)
    requires
        off < d.len() <= MAX_UDP_PAYLOAD,
        d == w.d,
        !rx_over(kp, f),
        open_next_kp(w, off, kp, f).4 == d.len(),
    ensures
        kp_grown(kp, open_next_kp(w, off, kp, f).2),
        kp is None ==> open_next_kp(w, off, kp, f).2 is None,
{
    hide(rfc_unprotect_kp);
    let b = d.skip(off as int);
    assert(b.skip(0) =~= b);
    let u = rfc_unprotect_kp(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    let (p, n, e) = quic::walk_own::walk_own(b, walk_step(b, u.0));
    if !(n == 0 || n > b.len()) && e is None {
        assert(n == b.len());
        assert(open_from_kp(b, n, w.keys, u.1, u.2, w.largest, w.nn, w.now, w.pto).2 == u.1);
    }
    assert(rfc_open_datagram_kp(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto).1 == u.1);
    crate::qsg::kp::lemma_rx_moved(b, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
}

/// The passes behind the first (RFC 9000 §12.2) count no more than the walk would have: each packet once.
#[verifier::spinoff_prover]
proof fn lemma_passes_fails(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        w.keys.len() == 3,
        w.largest.len() == 3,
        pass_due(w, m, off, kp, f) ==> w.d.len() <= MAX_UDP_PAYLOAD && packet_at(w.d, off),
    ensures
        rx_failed(kp1, f1) + n.rx_log.len() <= rx_failed(kp, f) + m.rx_log.len() + walk_most(w.d, off, w.keys),
        seals_none(kp, kp1),
        kp_grown(kp, kp1),
        kp is None ==> kp1 is None,
        w.keys[2] is None ==> kp1 == kp,
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    hide(walk_most);
    hide(packet_after);
    hide(is_short);
    if pass_due(w, m, off, kp, f) {
        lemma_open_next(w, off, kp, f);
        lemma_one_fails(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
        lemma_most_step(w.d, off, w.keys);
        let r = open_next_kp(w, off, kp, f);
        if r.4 == w.d.len() {
            lemma_last_kp(w.d, off, w, kp, f);
        }
        if r.0.len() == 0 && r.1 is None {
            lemma_passes_fails(w, m, r.4, r.2, r.3, n, kp1, f1);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            assert(conn_step_pass(m, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false));
            lemma_taken_more(m, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
            lemma_passes_fails(w, b, r.4, r.2, r.3, n, kp1, f1);
        }
    }
}

/// The log's packets are those the connection processed, before the datagram and after it.
proof fn lemma_log_count(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(a, b, d),
    ensures
        got_pkts(a.log).len() == a.h3s.conn.rx_log.len(),
        got_pkts(b.log).len() == b.h3s.conn.rx_log.len(),
        is_open(b) ==> is_open(a),
        a.keys.len() == 3,
        !is_open(a) ==> b.log == a.log,
{
    reveal(rx_logged);
    reveal(crate::api_spec::qs_taken::recs_told);
    assert(rx_pkts(a.h3s.conn).len() == a.h3s.conn.rx_log.len());
    assert(rx_pkts(b.h3s.conn).len() == b.h3s.conn.rx_log.len());
}

/// Its packets are in the key phase's record.
proof fn lemma_spent_in(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(a, b, d),
        crate::keys_run::kp_later(a.kp, a.log, b.kp, a.log),
    ensures
        all_in(a.kp, a.log) ==> all_in(b.kp, b.log),
{
    if all_in(a.kp, a.log) {
        crate::rest_run::lemma_in_rx(a, b, d);
    }
}

/// The refeed: only the packets with a short header may fail or be taken.
#[verifier::spinoff_prover]
proof fn lemma_refed_count(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        a.keys.len() == 3,
    ensures
        fails(b) + b.h3s.conn.rx_log.len() <= fails(a) + a.h3s.conn.rx_log.len() + shorts_from(d, 0),
        seals_none(a.kp, b.kp),
        !is_open(a) ==> b.kp == a.kp,
{
    hide(rfc_open_datagram_kp);
    reveal(h3s_step_refeed_kp);
    let c = a.h3s.conn;
    let ks = seq![None, None, a.keys[2]];
    if opens_1rtt(c) && rfc_header(d, LOCAL_CID_LEN as nat) is Some {
        let o = rx_of_kp(c, ks, a.kp, a.failed_lh, qs_nn(a), d, now).0;
        lemma_refed_walk(d, ks, a.kp, a.failed_lh, largest3(c), qs_nn(a), now, c.v_pto_spec());
        if b.h3s.conn != c {
            lemma_taken_few(c, b.h3s.conn, path, quic::api_spec::pipe_step::again_len(c, path, d), o.packets, o.error, now, rand);
        }
    }
}

proof fn lemma_refed_walk(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair,
    now: u64, pto: u64)
    requires
        ks.len() == 3 && ks[0] is None && ks[1] is None,
    ensures
        ({
            let o = rfc_open_datagram_kp(d, rx_keys(ks, true), kp, f, largest, nn, now, pto);
            &&& rx_failed(o.1, o.2) + o.0.packets.len() <= rx_failed(kp, f) + shorts_from(d, 0)
            &&& seals_none(kp, o.1)
        }),
{
    hide(rfc_open_datagram_kp);
    lemma_dgram_fails(d, rx_keys(ks, true), kp, f, largest, nn, now, pto);
}

proof fn lemma_spent_refed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
        b.tls == a.tls,
    ensures
        spent(a, b, shorts_from(d, 0)),
{
    crate::keys_run::lemma_refeed_later(a, b, d, path, now, rand);
    lemma_spent_in(a, b, d);
    lemma_log_count(a, b, d);
    lemma_refed_count(a, b, d, path, now, rand);
    reveal(spent);
}

/// The packets of `d` that a connection as `a` tries: all but those with a short header, until the handshake is complete.
pub open spec fn first_try(a: SpecQuicServer, d: Seq<u8>) -> nat {
    if opens_1rtt(a.h3s.conn) {
        pkts_from(d, 0)
    } else {
        (pkts_from(d, 0) - shorts_from(d, 0)) as nat
    }
}

#[verifier::spinoff_prover]
proof fn lemma_spent_received(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
        b.tls == a.tls,
    ensures
        spent(a, b, first_try(a, d)),
{
    hide(pipe_mid);
    let c = a.h3s.conn;
    let ks = rx_keys(a.keys, opens_1rtt(c));
    lemma_log_count(a, b, d);
    crate::keys_run::lemma_open_later(c, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now, a.log);
    let w = pass_cx(c, a.keys, qs_nn(a), d, path, now, rand);
    let (rx, kp0, f0, m, c1) = crate::closing::lemma_pipe_walk(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh);
    assert(rx_of_kp(c, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now) == (rx, kp0, f0)) by {
        reveal(crate::closing::walk_is);
    }
    crate::closing::lemma_rx_first(c, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, rx, kp0, f0);
    lemma_rx_fails(c, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now, rx, kp0, f0);
    lemma_pipe_fails(w, c, rx, kp0, f0, m, c1, b.h3s.conn, b.kp, b.failed_lh);
    lemma_shorts_few(d, 0);
    lemma_spent_in(a, b, d);
    reveal(spent);
}

/// `lemma_dgram_fails` of the walk that `receive` takes from `c`.
#[verifier::spinoff_prover]
proof fn lemma_rx_fails(c: SpecConn, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair, d: Seq<u8>, now: u64,
    rx: SpecRx, kp0: Option<SpecKeyPhase>, f0: nat)
    requires
        keys.len() == 3,
        crate::closing::walk_is(c, keys, kp, f, nn, d, now, rx, kp0, f0),
    ensures
        rx_failed(kp0, f0) + rx.packets.len() + walk_most(d, rx.end, rx_keys(keys, opens_1rtt(c))) <= rx_failed(kp, f) + walk_most(d, 0, rx_keys(keys, opens_1rtt(c))),
        rx_keys(keys, opens_1rtt(c))[2] is None ==> kp0 == kp,
        seals_none(kp, kp0),
{
    hide(rfc_open_datagram_kp);
    let ks = rx_keys(keys, opens_1rtt(c));
    let (largest, pto) = (largest3(c), c.v_pto_spec());
    let y = rfc_open_datagram_kp(d, ks, kp, f, largest, nn, now, pto);
    lemma_dgram_fails(d, ks, kp, f, largest, nn, now, pto);
    assert(y == (rx, kp0, f0)) by {
        reveal(crate::closing::walk_is);
    }
}

/// The pipeline's passes, `on_datagram`'s and those behind it, count no more than the first walk would have to the datagram's end.
#[verifier::spinoff_prover]
proof fn lemma_pipe_fails(w: PassCx, c: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, m: SpecConn, c1: SpecConn, c2: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_mid(w, c, rx, kp, f, m, c1, c2, kp1, f1),
        first_ok(w.d, rx),
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        rx_failed(kp1, f1) + c2.rx_log.len() <= rx_failed(kp, f) + c.rx_log.len() + rx.packets.len() + walk_most(w.d, rx.end, w.keys),
        kp1 == kp || (rx.end < w.d.len() && seals_none(kp, kp1) && kp_grown(kp, kp1) && (kp is None ==> kp1 is None)
            && (w.keys[2] is None ==> kp1 == kp)),
{
    let len = w.d.len() as usize;
    lemma_taken_more(c, m, w.path, len, rx.packets, rx.error, w.now, w.rand, true);
    crate::closing::lemma_passes_close_kept(w, m, rx.end, kp, f, c1, kp1, f1);
    // with no pass due `passes` leaves all as it was
    if pass_due(w, m, rx.end, kp, f) {
        lemma_passes_fails(w, m, rx.end, kp, f, c1, kp1, f1);
    } else {
        assert(c1 == m && kp1 == kp && f1 == f);
    }
}

/// What each part of a receive spends, if it fed `d` again (`refed`) or not.
pub open spec fn parts_spent(old: SpecQuicServer, d: Seq<u8>, new: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer, refed: bool) -> bool {
    let n = shorts_from(d, 0);
    &&& spent(old, s1, first_try(old, d)) && spent(s1, s2, 0) && spent(s3, s3c, 0) && spent(s3c, new, 0)
    &&& if refed { spent(s2, s2b, n) && spent(s2b, s3, 0) && new.stash is None && !opens_1rtt(old.h3s.conn) } else { s3 == s2 }
    &&& new.stash is None || new.stash == old.stash || (new.stash matches Some(x) && x.0 == d && !opens_1rtt(old.h3s.conn))
    &&& new.log == s3.log && new.tls == s3.tls && same_gen(s3.kp, new.kp)
}

/// `settle` calls neither TLS nor the pipeline.
proof fn lemma_spent_settled(s3: SpecQuicServer, s3c: SpecQuicServer, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s3, s3c, now),
        qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev),
        qs_kp_glue(s3c, new),
    ensures
        spent(s3, s3c, 0) && spent(s3c, new, 0),
        new.log == s3.log && new.tls == s3.tls && same_gen(s3.kp, new.kp),
{
    lemma_spent_close(s3, s3c, now);
    lemma_aead_shuts(s3, s3c, now);
    crate::why_known::lemma_settle_aside(SpecQuicServer { stash: new.stash, ..s3c }, new, ev);
    assert(new.log == s3c.log && new.tls == s3c.tls) by {
        reveal(crate::api_spec::tls_broke::aside_told);
    }
    lemma_spent_glue(s3c, new);
    lemma_glue_gen(s3c, new);
}

/// A step that logs nothing starts no key phase.
proof fn lemma_glue_gen(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
        b.log == a.log,
    ensures
        same_gen(a.kp, b.kp),
{
    reveal(one_rtt_from);
    reveal(installed);
}

/// What TLS's step does of it.
proof fn lemma_spent_tls(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
        crate::api_spec::tls_broke::tls_told(a, b),
    ensures
        spent(a, b, 0),
{
    assert(!is_open(a) ==> b.log == a.log && b.tls == a.tls) by {
        reveal(crate::api_spec::tls_broke::tls_told);
    }
    lemma_spent_glue(a, b);
}

#[verifier::spinoff_prover]
proof fn lemma_receive_parts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        parts_spent(old, d, new, s1, s2, s2b, s3, s3c, refed),
{
    let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    lemma_spent_received(old, s1, d, path, now, r.conn);
    lemma_spent_tls(s1, s2);
    if refed {
        lemma_spent_refed(s2, s2b, d, path, now, r.refeed);
        lemma_spent_tls(s2b, s3);
    }
    lemma_live_after(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_spent_settled(s3, s3c, now, new, ev);
    refed
}

/// `receive`, up to the limits' check and after it: each packet of `d` is counted once.
pub proof fn lemma_receive_mid_spent(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        qs_close_due(s3, now) && is_open(s3) ==> is_open(old) && due_cause(old, new, pkts_from(d, 0)),
        is_open(new) ==> is_open(old) && reach(new) <= reach(old) + pkts_from(d, 0),
        seals_none(old.kp, new.kp),
        over_kept(old, new),
{
    let refed = lemma_receive_parts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(qs_aead_close(s3, s3c, now));
    lemma_parts_sum(old, d, now, new, s1, s2, s2b, s3, s3c, refed);
}

#[verifier::spinoff_prover]
proof fn lemma_parts_sum(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer, refed: bool)
    requires
        parts_spent(old, d, new, s1, s2, s2b, s3, s3c, refed),
        qs_aead_close(s3, s3c, now),
    ensures
        qs_close_due(s3, now) && is_open(s3) ==> is_open(old) && due_cause(old, new, pkts_from(d, 0)),
        is_open(new) ==> is_open(old) && reach(new) <= reach(old) + pkts_from(d, 0),
        seals_none(old.kp, new.kp),
        over_kept(old, new),
{
    hide(pkts_from);
    hide(shorts_from);
    let n = first_try(old, d);
    let m = if refed { n + shorts_from(d, 0) } else { n };
    lemma_shorts_few(d, 0);
    lemma_spent_trans(old, s1, s2, n, 0);
    if refed {
        lemma_spent_trans(old, s2, s2b, n, shorts_from(d, 0));
        lemma_spent_trans(old, s2b, s3, m, 0);
    }
    if qs_close_due(s3, now) && is_open(s3) {
        lemma_due_cause(old, s3, new, m, pkts_from(d, 0), now);
    }
    lemma_spent_trans(old, s3, s3c, m, 0);
    lemma_spent_trans(old, s3c, new, m, 0);
    reveal(spent);
}

/// A connection whose handshake is complete stays so through the pipeline.
proof fn lemma_pipe_live(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        o.v_conn_spec().v_live(PacketKind::OneRtt) ==> s1.v_conn_spec().v_live(PacketKind::OneRtt),
{
    let c = o.h3s.conn;
    let x = rx_of_kp(c, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    let rx = x.0;
    let w = pass_cx(c, o.keys, qs_nn(o), d, path, now, rand);
    let (m, c1) = crate::closing::lemma_pipe_states(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh);
    lemma_pass_moved(c, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    lemma_passes_moved(c, w, m, rx.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(c, PacketKind::OneRtt);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(c1, PacketKind::OneRtt);
    if rx.reset_tail is Some {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(s1.h3s.conn, PacketKind::OneRtt);
    }
}

/// The steps after it too: up to the stash's rule.
proof fn lemma_close_live(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_aead_close(a, b, now),
    ensures
        a.v_conn_spec().v_live(PacketKind::OneRtt) ==> b.v_conn_spec().v_live(PacketKind::OneRtt),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(a.h3s.conn, PacketKind::OneRtt);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(b.h3s.conn, PacketKind::OneRtt);
}

/// A receive that completed the handshake keeps no datagram, and one after it neither.
#[verifier::spinoff_prover]
proof fn lemma_live_after(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> new.stash is None,
        new.stash is None || new.stash == old.stash || (new.stash matches Some(x) && x.0 == d && !opens_1rtt(old.h3s.conn)),
{
    lemma_pipe_live(old, d, path, now, r.conn, s1);
    assert(v_fed_kept(s2.v_conn_spec(), s1.v_conn_spec()));
    lemma_close_live(s3, s3c, now);
}

/// The limits' check of a pump that refed the stash.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_mid_spent(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c),
        new.stash == old.stash || new.stash is None,
    ensures
        pump_refeeds(old, s2) && qs_close_due(s3, now) && is_open(s3) ==> is_open(old) && due_cause(old, new, 0),
        is_open(new) ==> is_open(old) && reach(new) <= reach(old),
        seals_none(old.kp, new.kp),
        over_kept(old, new),
{
    lemma_spent_tls(old, s2);
    assert(new.log == s3c.log && new.tls == s3c.tls) by {
        reveal(crate::api_spec::tls_broke::aside_told);
    }
    lemma_spent_glue(s3c, new);
    lemma_glue_gen(s3c, new);
    if pump_refeeds(old, s2) {
        let (d, p) = old.stash->Some_0;
        lemma_pump_refed_spent(old, d, p, now, r, new, s2, s2b, s3, s3c);
    } else {
        lemma_spent_stash(s2, s3c);
        lemma_spent_trans(old, s2, s3c, 0, 0);
        lemma_spent_trans(old, s3c, new, 0, 0);
        reveal(spent);
    }
}

/// The stash is no part of it.
proof fn lemma_spent_stash(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b == (SpecQuicServer { stash: b.stash, ..a }),
    ensures
        spent(a, b, 0),
{
    reveal(spent);
}

proof fn lemma_pump_refed_spent(old: SpecQuicServer, d: Seq<u8>, p: PathId, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        old.stash == Some((d, p)),
        pump_refeed_kp(true, old.stash, s2, now, r, s2b, s3, s3c),
        new.stash == s3c.stash,
        spent(old, s2, 0),
        spent(s3c, new, 0),
        new.log == s3c.log && new.tls == s3c.tls,
        same_gen(s3c.kp, new.kp),
    ensures
        qs_close_due(s3, now) && is_open(s3) ==> is_open(old) && due_cause(old, new, 0),
        is_open(new) ==> is_open(old) && reach(new) <= reach(old),
        seals_none(old.kp, new.kp),
        over_kept(old, new),
{
    let n = shorts_from(d, 0);
    lemma_spent_refed(s2, s2b, d, p, now, r.refeed);
    lemma_spent_tls(s2b, s3);
    lemma_spent_close(s3, s3c, now);
    lemma_aead_shuts(s3, s3c, now);
    lemma_spent_trans(old, s2, s2b, 0, n);
    lemma_spent_trans(old, s2b, s3, n, 0);
    if qs_close_due(s3, now) && is_open(s3) {
        lemma_due_cause(old, s3, new, n, 0, now);
    }
    lemma_spent_trans(old, s3, s3c, n, 0);
    lemma_spent_trans(old, s3c, new, n, 0);
    reveal(spent);
}

pub proof fn lemma_receive_spent(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        is_open(new) ==> is_open(old) && reach(new) <= reach(old) + pkts_from(d, 0),
        seals_none(old.kp, new.kp),
        over_kept(old, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_mid_spent(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

pub proof fn lemma_pump_spent(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        is_open(new) ==> is_open(old) && reach(new) <= reach(old),
        seals_none(old.kp, new.kp),
        over_kept(old, new),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_pump_mid_spent(old, now, r, new, s2, s2b, s3, s3c);
}

/// `transmit`'s key phase: from `v`, the one its packets are sealed in, to `b`: at most one more, if a 1-RTT packet is among `ps`.
pub open spec fn seals_one(v: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, ps: Option<Seq<SpecOutPacket>>) -> bool {
    b matches Some(y) ==> (v matches Some(x) && y.gen == x.gen && y.sent <= x.sent + if ps is Some && has_one_rtt(ps->Some_0) { 1nat } else { 0 })
}

/// `transmit`: nothing more failed or was taken; if it closed for the limits, for `tx_cause`; and it counts what it sealed.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_spent(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        reach(new) <= reach(old),
        new.log == old.log && new.tls == old.tls,
        same_gen(qs_updated(old, now, p is Some).kp, new.kp),
        !is_open(old) ==> same_gen(old.kp, new.kp),
        !is_open(old) ==> qs_updated(old, now, p is Some).kp == old.kp,
        is_open(old) && qs_close_due(qs_updated(old, now, p is Some), now) ==> tx_cause(old, qs_updated(old, now, p is Some), new),
        all_in(old.kp, old.log) ==> all_in(new.kp, new.log),
        p is Some && has_one_rtt(new.h3s.conn.v_out_log().last().packets) ==> (new.kp matches Some(y) ==> y.first_tx is Some),
        seals_none(old.kp, qs_updated(old, now, p is Some).kp),
        seals_one(qs_updated(old, now, p is Some).kp, new.kp, match p {
            Some(_) => Some(new.h3s.conn.v_out_log().last().packets),
            None => None,
        }),
{
    reveal(transmit_step);
    let v = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(v, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    assert(m.kp == v.kp && m.log == v.log);
    if p is Some {
        let l = new.v_conn_spec().v_out_log().last();
        crate::qsg::kp::lemma_protect_keeps(l, m.keys, m.kp);
        crate::updates::lemma_transmit_shape(old, now, new, p->Some_0, out);
        if m.kp is Some {
            lemma_sent_one(l.packets, m.keys, m.kp->Some_0);
            assert(crate::api_spec::qs_sealed::tx_counted(v, new, l.packets, out) && out.len() == quic::datagram::packets_len(l.packets)) by {
                reveal(crate::api_spec::qs_sealed::tx_sealed);
            }
        }
    }
    if is_open(old) && qs_close_due(v, now) {
        lemma_spent_updated(old, v, now, p is Some);
        lemma_due_cause(old, v, new, 0, 0, now);
        if all_in(old.kp, old.log) && v.kp != old.kp {
            lemma_updated_over(old, v, new, now);
        }
    }
    if all_in(old.kp, old.log) {
        assert(all_in(v.kp, v.log)) by {
            lemma_spent_updated(old, v, now, p is Some);
            reveal(spent);
        }
        reveal(all_in);
    }
}

/// A key phase just begun has sealed nothing: what is due then is due for the packets that failed.
proof fn lemma_updated_over(old: SpecQuicServer, v: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        v == qs_updated(old, now, true),
        v.kp != old.kp,
        qs_close_due(v, now),
        new.log == old.log,
    ensures
        reach(old) > integ_limit() + got_pkts(new.log).len(),
{
}

/// Our own key update counts nothing: the new phase has sealed no packet.
proof fn lemma_spent_updated(old: SpecQuicServer, v: SpecQuicServer, now: u64, sends: bool)
    requires
        v == qs_updated(old, now, sends),
    ensures
        spent(old, v, 0),
{
    reveal(spent);
    reveal(all_in);
}

/// Only its last packet is a 1-RTT one.
#[verifier::spinoff_prover]
proof fn lemma_sent_one(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    requires
        ps.len() > 0,
        quic::conn::one_rtt_last(ps),
    ensures
        ({
            let z = protect_keyed_kp(ps, keys, k).1;
            &&& z.gen == k.gen && z.failed == k.failed && z.sent <= k.sent + if has_one_rtt(ps) { 1nat } else { 0 }
            &&& k.first_tx is Some ==> z.first_tx == k.first_tx
            &&& z.sent > k.sent ==> z.first_tx is Some
            &&& z.rx == k.rx
        }),
{
    hide(rfc_protect_kp);
    hide(rfc_protect);
    let q = ps.drop_last();
    assert forall|i: int| 0 <= i < q.len() implies !((#[trigger] q[i]).kind is OneRtt) by {
        assert(q[i] == ps[i]);
    }
    crate::updates::lemma_sealed_sum(q, keys, k);
    assert(ps.last() == ps[ps.len() - 1]);
}

/// The calls that take no datagram, and do not send or pump.
pub proof fn lemma_other_spent(old: SpecQuicServer, new: SpecQuicServer)
    requires
        ({
            ||| exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev)
            ||| exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev)
            ||| crate::why_known::app_call(old, new)
        }),
    ensures
        reach(new) <= reach(old),
        new.log == old.log && new.tls == old.tls,
        same_gen(old.kp, new.kp),
        seals_none(old.kp, new.kp),
{
    if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
        reveal(timeout_step);
    } else {
        assert(qs_h3s_only(old, new)) by {
            reveal(qs_reset_step);
            reveal(respond_step);
            reveal(send_body_step);
        }
    }
}

/// The first walk over the accepting datagram, up to the first packet in error: each packet once.
proof fn lemma_accept_walk(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>, nn: SpecKeyPair)
    ensures
        d.len() <= MAX_UDP_PAYLOAD ==> rfc_open_datagram_kp(d, ks, None, 0, largest, nn, 0, 0).2
            + quic::protect::rfc_open_datagram(d, ks, largest).packets.len() + walk_most(d, quic::protect::rfc_open_datagram(d, ks, largest).end, ks)
            <= walk_most(d, 0, ks),
{
    hide(rfc_open_datagram_kp);
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_open_datagram_kp_none(d, ks, 0, largest, nn, 0, 0);
    }
    lemma_dgram_fails(d, ks, None, 0, largest, nn, 0, 0);
}

/// The packets that the first datagram brought the connection, and those of it that failed: each once, over all the passes.
#[verifier::spinoff_prover]
proof fn lemma_accept_took(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn, f: nat)
    requires
        quic::api_spec::pipe_step::accept_counted(d, path, now, rand, tp, k, c, f),
        quic::api_spec::pipe_step::accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
        k.len() == 3,
    ensures
        f + c.rx_log.len() <= pkts_from(d, 0),
{
    reveal(quic::api_spec::pipe_step::accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] quic::api_spec::pipe_step::accept_mid(d, path, now, rand, tp, k, c0, c, f);
    let gk = rx_keys(k, false);
    let rx = quic::protect::rfc_open_datagram(d, gk, seq![None, None, None]);
    let (m, kp, nn) = choose|m: SpecConn, kp: Option<SpecKeyPhase>, nn: SpecKeyPair| conn_step_on_datagram(c0, m, path, d.len() as usize,
        rx.packets, rx.error, now, rand) && conn_inv(m) && #[trigger] passes(accept_cx(d, path, now, rand, k, nn), m, rx.end, None,
        accept_failed(d, k), c, kp, f);
    assert(c0.rx_log.len() == 0);
    assert(conn_step_pass(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true)) by {
        reveal(conn_step_on_datagram);
    }
    lemma_taken_more(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    // a datagram too long for a UDP payload makes no connection
    assert(d.len() <= MAX_UDP_PAYLOAD) by {
        crate::cids::lemma_accept_by(d, path, now, rand, tp, k, c);
    }
    let w = accept_cx(d, path, now, rand, k, nn);
    assert(gk.len() == 3);
    quic::api_spec::passes::lemma_first_none(d, gk, seq![None, None, None]);
    lemma_passes_fails(w, m, rx.end, None, accept_failed(d, k), c, kp, f);
    lemma_accept_walk(d, gk, seq![None, None, None], k[0]->Some_0);
    reveal(accept_failed);
    lemma_shorts_few(d, 0);
    assert(walk_most(d, 0, gk) <= pkts_from(d, 0)) by {
        reveal(walk_most);
    }
}

/// A connection just accepted.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_spent(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        reach(q) <= pkts_from(d, 0),
        seals_none(None, q.kp),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    assert(accept_datagram_step(d, path, now, r.conn, tp, k, Some(c)) && k.len() == 3);
    lemma_accept_took(d, path, now, r.conn, tp, k, c, s1.failed_lh);
    assert(got_pkts(s1.log).len() == c.rx_log.len()) by {
        reveal(crate::api_spec::qs_taken::born_logged);
        reveal(crate::api_spec::qs_link::pkts_told);
        assert(rx_pkts(c).len() == c.rx_log.len());
    }
    crate::pkts_run::lemma_no_rx_pkts(s1.log, s2.log);
    crate::pkts_run::lemma_no_rx_pkts(s2.log, q.log);
}

} // verus!
