//! A good run with an end (docs/areas, mastercheck): the client Initial of RFC 9001 Appendix A.2 carries bytes that are no
//! ClientHello, and the server answers with TLS's alert in a CONNECTION_CLOSE. The master statement accepts the history: a packet
//! opened, TLS fed, the transport parameters with their drawn token, a packet sent and a close with its reason.
#[cfg(verus_keep_ghost)]
use vstd::imap::IMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::hello::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, is_token, retry_token, Token};
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::{out_packet_len, SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_protect_g, rfc_unprotect};
#[cfg(verus_keep_ghost)]
use quic::reassembly::{lemma_contiguous_is, lemma_received_push, rfc_received};
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, server_tp_wf, spec_server_tp_bytes, SpecTp};
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;
#[cfg(verus_keep_ghost)]
use tls::codes::ALERT_UNEXPECTED_MESSAGE;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_token;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// Our transport parameters: the configuration's, the client's first ID, the ID drawn first from `pool` and the token our static key gives it.
pub open spec fn b_params(cfg: SpecConfig, pool: Seq<u8>, odcid: Seq<u8>) -> SpecTp {
    SpecTp {
        original_destination_connection_id: Some(odcid),
        retry_source_connection_id: None,
        initial_source_connection_id: Some(pool.subrange(0, 8)),
        stateless_reset_token: Some(rfc_reset_token(cfg.reset_key, pool.subrange(0, 8))),
        ..cfg.params@
    }
}

/// The answer: one Initial packet with the alert `unexpected_message` (RFC 9001 §4.8, RFC 8446 §6.2).
pub open spec fn b_close(pool: Seq<u8>, to: Seq<u8>) -> SpecOutPacket {
    SpecOutPacket {
        kind: PacketKind::Initial,
        dcid: to,
        scid: pool.subrange(0, 8),
        pn: 0,
        pn_len: 4,
        frames: seq![
            SpecFrame::ConnectionClose { app: false, error_code: ALERT_UNEXPECTED_MESSAGE, frame_type: 0, reason: Seq::empty() },
        ],
        padding: 0,
        spin: false,
    }
}

pub open spec fn b_acts(p: SpecPlain, ch: Seq<u8>, pool: Seq<u8>) -> Seq<Act> {
    Seq::empty().push(Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }).push(Act::Tls { level: Level::Initial, data: ch, rand: 2 }).push(
        Act::Sent { at: 4, ps: Seq::empty().push(b_close(pool, p.scid)), gens: Seq::empty().push(0) },
    )
}

/// Their bytes.
#[verifier::opaque]
pub open spec fn b_tp(cfg: SpecConfig, pool: Seq<u8>, odcid: Seq<u8>) -> Seq<u8> {
    spec_server_tp_bytes(b_params(cfg, pool, odcid))
}

pub open spec fn b_life(cfg: SpecConfig, p: SpecPlain, ch: Seq<u8>, pool: Seq<u8>) -> Life {
    Life {
        odcid: p.dcid,
        tp: b_tp(cfg, pool, p.dcid),
        out: Map::empty(),
        ids: IMap::empty().insert(0, (2, crate::io::RAND_POOL as int)),
        chals: IMap::empty(),
        acts: b_acts(p, ch, pool),
    }
}

/// The history: `hello`'s and the answer `w`.
pub open spec fn answered_run(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, w: Seq<u8>) -> Seq<Ev> {
    a_run(cfg, read, pool, from, d).push(Ev::Sent { now: read, to: from, bytes: w, ok: true })
}

/// That history, the answer being the packet `b_close`, protected.
pub open spec fn b_run(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, p: SpecPlain, d: Seq<u8>) -> Seq<Ev> {
    answered_run(cfg, read, pool, from, d, rfc_protect_g(b_close(pool, p.scid), rfc_initial_keys(p.dcid).tx, false))
}

/// What the lemmas below need of the history and the packet, the datagram `d` left as it is: this run, or a longer one that
/// begins so.
pub open spec fn alert_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>) -> bool {
    &&& hello(h, cfg, read, from, d)
    &&& h.len() >= 5 && h[2] == (Ev::Rand { bytes: two_pools(pool) })
    &&& h[4] == (Ev::Sent { now: read, to: from, bytes: w, ok: true })
    &&& l.odcid == p.dcid && l.tp == b_tp(cfg, pool, p.dcid) && l.out == Map::<u64, Seq<u8>>::empty()
    &&& l.ids == IMap::<u64, (int, int)>::empty().insert(0, (2, crate::io::RAND_POOL as int))
    &&& l.acts.len() >= 3
    &&& l.acts[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p })
    &&& l.acts[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 })
    &&& l.acts[2] == (Act::Sent { at: 4, ps: Seq::empty().push(b_close(pool, p.scid)), gens: Seq::empty().push(0) })
    &&& pool.len() == crate::io::RAND_POOL
    &&& d.len() == 1200
    &&& ch.len() == 241 && ch[0] != tls::codes::HT_CLIENT_HELLO
    &&& p.kind is Initial && p.dcid.len() == 8 && p.scid.len() == 0
    &&& p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }]
    &&& server_tp_wf(b_params(cfg, pool, p.dcid))
}

/// This run.
pub open spec fn alerted(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>) -> bool {
    &&& alert_first(h, cfg, l, p, ch, read, pool, from, d, w)
    &&& h.len() == 5
    &&& l == b_life(cfg, p, ch, pool)
}

/// The bytes sent are the packet's protection.
#[verifier::opaque]
pub open spec fn sealed_as(w: Seq<u8>, pool: Seq<u8>, p: SpecPlain) -> bool {
    w == rfc_protect_g(b_close(pool, p.scid), rfc_initial_keys(p.dcid).tx, false)
}

/// The header of `d` names the client's ID and brings no token.
pub open spec fn plain_header(d: Seq<u8>, p: SpecPlain) -> bool {
    rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::Long { dcid, token, .. }) && dcid == p.dcid && token.len() == 0
}

// Opaque names for clauses that several lemmas only hand on: opened, each costs its body again.
#[verifier::opaque]
pub open spec fn fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> packet_allowed(h, cfg, l, a, now, to, ps, #[trigger] gens_at(gens, j), j)
}

#[verifier::opaque]
pub open spec fn opened_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain) -> bool {
    opened_ok(h, cfg, l, a, at, off, gen, seen, p)
}

pub proof fn lemma_opened_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain, n: nat)
    requires
        taken_ok(h, cfg, l, a, at, off, gen, seen, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind)) == Ok::<(Option<SpecPlain>, nat),
            (u64, SpecPlain)>((Some(p), n)),
    ensures
        opened_fine(h, cfg, l, a, at, off, gen, seen, p),
{
    reveal(opened_fine);
}

/// The act that opens a packet, of this turn, is allowed: the rest of `act_ok`.
pub proof fn lemma_opened_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        opened_fine(h, cfg, l, a, at, off, gen, seen, p),
        this_turns(h, a, at),
        !discarded(h, cfg, l, a, p.kind),
        a.len() > 0 ==> !(a.last() is Gone),
        settled(h, cfg, l, a),
        a.len() == 0 ==> p.kind is Initial && p.dcid == l.odcid && l.odcid.len() >= 8 && dcid_of(ev_data(h[at])) == Some(p.dcid) && !stopped(h, at),
    ensures
        act_fine(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    assert(opened_ok(h, cfg, l, a, at, off, gen, seen, p)) by {
        reveal(opened_fine);
    }
    lemma_keys_there(h, cfg, l, a, p.kind);
    lemma_allowed_open(h, cfg, l, a, at, off, gen, seen, p);
}

proof fn lemma_keys_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        !discarded(h, cfg, l, a, k),
    ensures
        !keys_gone(h, cfg, l, a, k),
{
    reveal(keys_gone);
}

proof fn lemma_allowed_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        opened_ok(h, cfg, l, a, at, off, gen, seen, p),
        this_turns(h, a, at),
        !keys_gone(h, cfg, l, a, p.kind),
        a.len() > 0 ==> !(a.last() is Gone),
        settled(h, cfg, l, a),
        a.len() == 0 ==> p.kind is Initial && p.dcid == l.odcid && l.odcid.len() >= 8 && dcid_of(ev_data(h[at])) == Some(p.dcid) && !stopped(h, at),
    ensures
        act_fine(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    hide(opened_ok);
    reveal(act_fine);
}

#[verifier::opaque]
pub open spec fn act_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    act_ok(h, cfg, l, a, x)
}

#[verifier::opaque]
pub open spec fn acts_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> act_fine(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i])
}

#[verifier::opaque]
pub open spec fn tokens_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    tokens_ok(h, cfg, l) && ids_drawn_for(h, l)
}

#[verifier::opaque]
pub open spec fn life_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    life_ok(h, cfg, l)
}

proof fn lemma_plain_header(d: Seq<u8>, keys: Seq<Option<quic::aead::SpecKeyPair>>, lg: Seq<Option<u64>>, p: SpecPlain, n: nat)
    requires
        rfc_unprotect(d, keys, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), n)),
        p.kind is Initial,
        p.token.len() == 0,
    ensures
        plain_header(d, p),
{
}

// ---------------------------------------------------------------------------------------------------------------------
// What TLS makes of the bytes
// ---------------------------------------------------------------------------------------------------------------------

pub proof fn lemma_one_chunk(ch: Seq<u8>)
    ensures
        in_order_of(Seq::empty().push((0nat, ch))) == ch,
{
    let e = Seq::<(nat, Seq<u8>)>::empty();
    let m = rfc_received(e.push((0, ch)));
    lemma_received_push(e, 0, ch);
    assert(e.push((0nat, ch)).drop_last() =~= e);
    assert forall|k: nat| m.contains_key(k) <==> k < ch.len() by {}
    lemma_contiguous_is(m, ch.len());
    let o = in_order_of(e.push((0nat, ch)));
    assert(o.len() == ch.len());
    assert forall|k: int| 0 <= k < ch.len() implies o[k] == ch[k] by {
        assert(m.contains_key(k as nat));
    }
    assert(o =~= ch);
}

proof fn lemma_alert_frames(h: Seq<Ev>, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>)
    requires
        a.len() == 1,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        p.kind is Initial,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
    ensures
        crypto_chunks(frames_in(h, a), PacketKind::Initial) == Seq::empty().push((0nat, ch)),
        frames_in(h, a).len() == 1,
        frames_in(h, a)[0].f == p.frames[0],
{
    let g = frames_in(h, a);
    assert(frames_in(h, a.drop_last()) =~= Seq::<Fr>::empty());
    assert(g.len() == 1 && g[0].f == p.frames[0] && g[0].k is Initial);
    assert(g.drop_last() =~= Seq::<Fr>::empty());
    assert(crypto_chunks(g.drop_last(), PacketKind::Initial) =~= Seq::<(nat, Seq<u8>)>::empty());
    assert(crypto_chunks(g, PacketKind::Initial) =~= Seq::empty().push((0nat, ch)));
}

/// The pool is a turn's draw, not boot's.
pub proof fn lemma_turn_draw(h: Seq<Ev>)
    requires
        h.len() > 2,
        h[1] is Clock,
        !(h[2] is Clock),
    ensures
        tick_of(h, 2) == 1,
{
    reveal_with_fuel(tick_of, 3);
}

proof fn lemma_alert_fed(h: Seq<Ev>, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>)
    requires
        a.len() == 1,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        h.len() > 2 && h[1] is Clock && h[2] is Rand,
        ch.len() == 241,
        p.kind is Initial,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
    ensures
        tls_ok(h, a, Level::Initial, ch, 2),
{
    lemma_turn_draw(h);
    lemma_alert_frames(h, a, p, ch);
    lemma_one_chunk(ch);
    assert(tls_fed(a, Level::Initial) == 0) by {
        assert(tls_fed(a.drop_last(), Level::Initial) == 0);
    }
    assert(ch =~= ch.subrange(0, ch.len() as int));
}

/// TLS stops with the alert.
pub proof fn lemma_alert_stops(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ch: Seq<u8>)
    requires
        a.len() == 2,
        a[0] is Opened,
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
        ch.len() == 241,
        ch[0] != tls::codes::HT_CLIENT_HELLO,
    ensures
        tls(h, cfg, l, a).1.len() == 0,
        tls(h, cfg, l, a).2 == Some(ALERT_UNEXPECTED_MESSAGE),
        !(tls(h, cfg, l, a).0.phase is Complete),
{
    let b = a.drop_last();
    assert(b.last() == a[0]);
    assert(tls(h, cfg, l, b.drop_last()) == (tls_new(), Seq::<tls::flight::SpecTlsEvent>::empty(), None::<u64>));
    assert(tls(h, cfg, l, b) == (tls_new(), Seq::<tls::flight::SpecTlsEvent>::empty(), None::<u64>));
    assert(tls::server::spec_reader(tls_new(), Level::Initial) + ch =~= ch);
}

// ---------------------------------------------------------------------------------------------------------------------
// The close
// ---------------------------------------------------------------------------------------------------------------------

pub proof fn lemma_alert_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        tls(h, cfg, l, a).2 == Some(ALERT_UNEXPECTED_MESSAGE),
        a.len() == 2,
        a[0] is Opened,
        a[1] is Tls,
    ensures
        broken(h, cfg, l, a, false, ALERT_UNEXPECTED_MESSAGE),
        closed_by_us(h, a) is None,
        close_ok(h, cfg, l, a, PacketKind::Initial, false, ALERT_UNEXPECTED_MESSAGE),
{
    assert(a.drop_last().last() == a[0]);
    assert(closed_by_us(h, a.drop_last().drop_last()) is None);
    assert(closed_by_us(h, a.drop_last()) is None);
}

pub proof fn lemma_close_shape(pool: Seq<u8>, to: Seq<u8>)
    requires
        pool.len() == crate::io::RAND_POOL,
        to.len() == 0,
    ensures
        protect_ok(b_close(pool, to)),
        out_packet_len(b_close(pool, to)) <= 100,
        !eliciting(b_close(pool, to).frames),
{
    let p = b_close(pool, to);
    let f = p.frames[0];
    quic::api_spec::conn_vocab::critic::lemma_a_close_len(ALERT_UNEXPECTED_MESSAGE);
    assert(quic::frame::spec_frame_bytes(f).len() <= 18);
    assert(p.frames.skip(1) =~= Seq::<SpecFrame>::empty());
    assert(quic::payload::spec_frames_bytes(p.frames.skip(1)).len() == 0);
}

proof fn lemma_none_sealed(a: Seq<Act>, k: PacketKind, g: nat)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        sealed(a, k, g) == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a.last() == a[a.len() - 1]);
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !((#[trigger] a.drop_last()[i]) is Sent) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_none_sealed(a.drop_last(), k, g);
    }
}

/// Nothing was sent before.
pub proof fn lemma_nothing_out(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() == 2,
        !(a[0] is Sent),
        !(a[1] is Sent),
    ensures
        frames_out(h, a).len() == 0,
        pkts(h, a).len() == 0,
        forall|k: PacketKind, g: nat| #[trigger] sealed(a, k, g) == 0,
        forall|x: Addr| #[trigger] bytes_to(h, a, x) == 0,
{
    let b = a.drop_last();
    assert(b.last() == a[0]);
    assert(frames_out(h, b.drop_last()).len() == 0 && frames_out(h, b).len() == 0);
    assert(b.drop_last() =~= Seq::<Act>::empty());
    assert(pkts(h, b.drop_last()) =~= Seq::empty());
    assert(pkts(h, b) =~= Seq::empty());
    assert forall|k: PacketKind, g: nat| #[trigger] sealed(a, k, g) == 0 by {
        lemma_none_sealed(a, k, g);
    }
    assert forall|x: Addr| #[trigger] bytes_to(h, a, x) == 0 by {
        assert(b.drop_last().len() == 0 && a.last() == a[1]);
        assert(bytes_to(h, b.drop_last(), x) == 0);
        assert(bytes_to(h, b, x) == 0);
    }
}

pub proof fn lemma_no_token(key: Seq<u8>, tok: Seq<u8>, addr: Seq<u8>, now: u64)
    requires
        tok.len() == 0,
    ensures
        quic::api_spec::p10a::token_check(key, tok, addr, now) is NotOurs,
{
    hide(crypto::hmac::spec_hmac_sha256);
    assert forall|e: u64, a: Seq<u8>, o: Seq<u8>| !#[trigger] is_token(key, tok, e, a, o) by {
        if is_token(key, tok, e, a, o) {
            assert(retry_token(key, e, a, o).len() > 0);
        }
    }
}

pub proof fn lemma_alert_tp(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>)
    requires
        alert_first(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
    ensures
        tp_ok(h, cfg, l, pool.subrange(0, 8)),
        rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(b_params(cfg, pool, p.dcid)),
{
    reveal(b_tp);
    quic::tp::theorem_server_tp_roundtrip(b_params(cfg, pool, p.dcid));
    assert(l.acts[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }));
    assert(!(token_in(h, cfg, 3) is Valid)) by {
        if initial_of(d) is Some {
            let tok = initial_of(d)->Some_0.2;
            assert(tok.len() == 0);
            lemma_no_token(cfg.retry_key, tok, from.b@, read);
        }
    }
}

/// The packet is one the connection may send.
proof fn lemma_alert_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, scid: Seq<u8>, pool: Seq<u8>, s: Seq<Fr>, now: u64, to: Addr)
    requires
        close_ok(h, cfg, l, a, PacketKind::Initial, false, ALERT_UNEXPECTED_MESSAGE),
    ensures
        frame_ok(
            h,
            cfg,
            l,
            a,
            s + frs(PacketKind::Initial, 0, now, to, b_close(pool, scid).frames.take(0)),
            PacketKind::Initial,
            0,
            to,
            b_close(pool, scid).frames[0],
        ),
{
}

/// Every frame of packet `j` may be sent.
#[verifier::opaque]
pub open spec fn frames_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int) -> bool {
    forall|i: int| 0 <= i < ps[j].frames.len() ==> frame_ok(
        h,
        cfg,
        l,
        a,
        frames_out(h, a) + frames_of(now, to, ps.take(j)) + frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i)),
        ps[j].kind,
        ps[j].pn,
        to,
        #[trigger] ps[j].frames[i],
    )
}

/// Before any acknowledgement four bytes hold the packet number.
pub proof fn lemma_unacked_len(fs: Seq<Fr>, k: PacketKind, pn: u64)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is Ack),
        pn < 100,
    ensures
        quic::pn::pn_len_ok(pn, top_named(fs, k), 4),
    decreases fs.len(),
{
    vstd::arithmetic::power2::lemma2_to64();
    if fs.len() > 0 {
        assert(!(fs[fs.len() - 1].f is Ack));
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]).f is Ack) by {
            assert(!(fs[i].f is Ack));
        }
        lemma_unacked_len(fs.drop_last(), k, pn);
    }
}

/// `packet_allowed`, clause by clause.
pub proof fn lemma_packet_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        protect_ok(ps[j]),
        quic::pn::pn_len_ok(ps[j].pn, top_named(frames_in(h, a), ps[j].kind), ps[j].pn_len as nat),
        forall|i: int| 0 <= i < j ==> !((#[trigger] ps[i]).kind is OneRtt),
        forall|i: int| 0 <= i < ps[j].frames.len() ==> !((#[trigger] ps[j].frames[i]) is RetireConnectionId),
        keys_of(h, cfg, l, a, ps[j].kind, gens[j]) is Some && !space_done(h, cfg, l, a, ps[j].kind),
        gen_ok(h, cfg, l, a, ps[j], gens[j]),
        sealed(a, ps[j].kind, gens[j]) < quic::api_spec::p4d::conf_limit(),
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == ps[j].kind ==> pkts(h, a)[i].pn < ps[j].pn,
        forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != ps[j].kind && ps[i].dcid == ps[j].dcid,
        cid_for(h, a, ps[j].dcid, to) || theirs(frames_in(h, a), a, ps[j].dcid) && id_goes(h, a, ps[j].dcid, to) && forall|i: int| 0 <= i < ps[j].frames.len() ==> (
        #[trigger] ps[j].frames[i]) is ConnectionClose,
        ps[j].kind is OneRtt || tp_ok(h, cfg, l, ps[j].scid),
        frames_fine(h, cfg, l, a, now, to, ps, j),
    ensures
        packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
    reveal(frames_fine);
}

proof fn lemma_to_client(h: Seq<Ev>, a: Seq<Act>, q: SpecOutPacket, to: Addr)
    requires
        a.len() == 2 && a[1] is Tls,
        a[0] matches Act::Opened { p, .. } && p.scid == q.dcid,
        q.frames.len() == 1 && q.frames[0] is ConnectionClose,
    ensures
        theirs(frames_in(h, a), a, q.dcid) && id_goes(h, a, q.dcid, to),
        forall|i: int| 0 <= i < q.frames.len() ==> (#[trigger] q.frames[i]) is ConnectionClose,
{
    assert forall|n: int, y: Addr| 0 <= n < a.len() implies !#[trigger] sent_with(h, a[n], q.dcid, y) by {
        assert(n == 0 || n == 1);
    }
}

proof fn lemma_first_undiscarded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() == 2 && a[0] is Opened && a[1] is Tls,
        a[0]->Opened_p.kind is Initial,
    ensures
        !space_done(h, cfg, l, a, PacketKind::Initial),
{
    hide(tls::server::spec_on_crypto);
    let b = a.drop_last();
    let c = b.drop_last();
    assert(b.last() == a[0] && c.len() == 0);
    assert(tls(h, cfg, l, c) == (tls_new(), Seq::<tls::flight::SpecTlsEvent>::empty(), None::<u64>));
    assert(tls(h, cfg, l, b) == tls(h, cfg, l, c));
    let (d, r) = (a[1]->Tls_data, a[1]->Tls_rand);
    quictls::qsg::hello::lemma_hello_order(cfg.chains, l.tp, tls_new(), a[1]->Tls_level, d, tls_rand(h, r));
    if tls_over(h, cfg, l, a) {
        let x = tls::flight::SpecTlsEvent::Complete;
        let e = tls(h, cfg, l, a).1;
        let i = choose|i: int| 0 <= i < e.len() && e[i] == x;
        let o = tls::server::spec_on_crypto(cfg.chains, l.tp, tls_new(), a[1]->Tls_level, d, tls_rand(h, r)).1;
        assert(o is Ok && o->Ok_0[i] is Complete);
    }
}

proof fn lemma_first_len(h: Seq<Ev>, a: Seq<Act>, q: SpecOutPacket)
    requires
        q.pn < 100 && q.pn_len == 4,
        a.len() == 2 && a[0] is Opened && a[1] is Tls,
        a[0]->Opened_p.frames.len() == 1 && a[0]->Opened_p.frames[0] is Crypto,
    ensures
        quic::pn::pn_len_ok(q.pn, top_named(frames_in(h, a), q.kind), q.pn_len as nat),
{
    let b = a.drop_last();
    assert(b.last() == a[0] && b.len() == 1);
    assert(frames_in(h, b.drop_last()).len() == 0);
    let g = frames_in(h, a);
    assert(g =~= frames_in(h, b));
    assert(g.len() == 1 && g[0].f == a[0]->Opened_p.frames[0]);
    lemma_unacked_len(frames_in(h, a), q.kind, q.pn);
}

/// `packet_allowed` of a first Initial packet with one frame, from its parts.
#[verifier::spinoff_prover]
proof fn lemma_packet_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        ps.len() == 1 && gens.len() == 1 && gens[0] == 0,
        ps[0].kind is Initial,
        protect_ok(ps[0]),
        a.len() == 2,
        a[0] matches Act::Opened { p, .. } && p.kind is Initial && p.scid == ps[0].dcid && p.frames.len() == 1 && p.frames[0] is Crypto,
        a[1] is Tls,
        ps[0].pn < 100 && ps[0].pn_len == 4,
        pkts(h, a).len() == 0,
        sealed(a, PacketKind::Initial, 0) == 0,
        tp_ok(h, cfg, l, ps[0].scid),
        ps[0].frames.len() == 1 && ps[0].frames[0] is ConnectionClose,
        frames_fine(h, cfg, l, a, now, to, ps, 0),
    ensures
        packet_allowed(h, cfg, l, a, now, to, ps, gens, 0),
{
    lemma_first_undiscarded(h, cfg, l, a);
    lemma_first_keys(h, cfg, l, a);
    lemma_first_len(h, a, ps[0]);
    lemma_to_client(h, a, ps[0], to);
    lemma_packet_is(h, cfg, l, a, now, to, ps, gens, 0);
}

proof fn lemma_alert_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, pool: Seq<u8>, now: u64, to: Addr,
    ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() == 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
        p.kind is Initial,
        p.scid.len() == 0,
        p.frames.len() == 1 && p.frames[0] is Crypto,
        pool.len() == crate::io::RAND_POOL,
        ps.len() == 1 && ps[0] == b_close(pool, p.scid),
        gens.len() == 1 && gens[0] == 0,
        tp_ok(h, cfg, l, pool.subrange(0, 8)),
        close_ok(h, cfg, l, a, PacketKind::Initial, false, ALERT_UNEXPECTED_MESSAGE),
    ensures
        packet_allowed(h, cfg, l, a, now, to, ps, gens, 0),
{
    lemma_close_shape(pool, p.scid);
    lemma_nothing_out(h, a);
    lemma_alert_frame(h, cfg, l, a, p.scid, pool, frames_out(h, a) + frames_of(now, to, ps.take(0)), now, to);
    assert(frames_fine(h, cfg, l, a, now, to, ps, 0)) by {
        reveal(frames_fine);
    }
    lemma_alert_parts(h, cfg, l, a, p, ch, pool, now, to, ps, gens);
}

/// What `lemma_packet_parts` asks, of this packet.
proof fn lemma_alert_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, pool: Seq<u8>, now: u64, to: Addr,
    ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() == 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
        p.kind is Initial,
        p.scid.len() == 0,
        p.frames.len() == 1 && p.frames[0] is Crypto,
        pool.len() == crate::io::RAND_POOL,
        ps.len() == 1 && ps[0] == b_close(pool, p.scid),
        gens.len() == 1 && gens[0] == 0,
        tp_ok(h, cfg, l, pool.subrange(0, 8)),
        frames_fine(h, cfg, l, a, now, to, ps, 0),
    ensures
        packet_allowed(h, cfg, l, a, now, to, ps, gens, 0),
{
    lemma_close_shape(pool, p.scid);
    lemma_nothing_out(h, a);
    lemma_packet_parts(h, cfg, l, a, now, to, ps, gens);
}

proof fn lemma_alert_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, pool: Seq<u8>, now: u64, to: Addr,
    ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() == 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
        p.kind is Initial,
        p.scid.len() == 0,
        p.frames.len() == 1 && p.frames[0] is Crypto,
        pool.len() == crate::io::RAND_POOL,
        ps.len() == 1 && ps[0] == b_close(pool, p.scid),
        gens.len() == 1 && gens[0] == 0,
        tp_ok(h, cfg, l, pool.subrange(0, 8)),
        close_ok(h, cfg, l, a, PacketKind::Initial, false, ALERT_UNEXPECTED_MESSAGE),
    ensures
        fits(h, cfg, l, a, now, to, ps, gens),
{
    lemma_alert_packet(h, cfg, l, a, p, ch, pool, now, to, ps, gens);
    lemma_alert_all(h, cfg, l, a, ps, gens, to, now);
}

proof fn lemma_alert_fresh(h: Seq<Ev>, cfg: SpecConfig, l: Life, pool: Seq<u8>, to: Seq<u8>)
    requires
        h.len() >= 5,
        h[1] is Clock,
        h[2] == (Ev::Rand { bytes: two_pools(pool) }),
        pool.len() == crate::io::RAND_POOL,
    ensures
        fresh_ok(h, cfg, l, 4, b_close(pool, to)),
{
    lemma_turn_draw(h);
    assert(cand_off(0) == 0);
    lemma_drawn_two(h, 4, Use::Id, pool, 2, 0);
}

/// Where the client is, and what came from there.
pub proof fn lemma_alert_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        d.len() == 1200,
        plain_header(d, p),
        l.odcid == p.dcid,
        born(l) == 3,
        a.len() == 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
    ensures
        current_path(h, cfg, l, a) == from,
        bytes_from(h, cfg, l, 4, from) >= 1200,
        bytes_for(h, l, 4, from) >= 1200,
        time_of(h, a) == read,
{
    let b = a.drop_last();
    assert(b.last() == a[0]);
    assert(current_path(h, cfg, l, b) == from);
    assert(!given_up(h, cfg, l, a, from)) by {
        assert forall|n: int| 0 <= n < a.len() implies !#[trigger] challenged(h, a, n, from, false) by {}
    }
    crate::critic::cut_short::lemma_failed_is_given_up(h, cfg, l, a, from);
    assert(ours(h, l, a, l.odcid));
    assert(dcid_of(d) == Some(p.dcid));
    assert(time_of(h, b) == read);
}

/// It is not over for another reason than the alert.
pub proof fn lemma_alert_only(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>)
    requires
        a.len() == 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
        p.kind is Initial,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
    ensures
        !closed_by_them(h, a),
        !was_reset(a),
        !spent(h, cfg, l, a),
{
    lemma_nothing_out(h, a);
    lemma_none_sent(h, a);
    let b = a.drop_last();
    assert(b =~= Seq::empty().push(a[0]));
    lemma_alert_frames(h, b, p, ch);
    let g = frames_in(h, a);
    assert(g =~= frames_in(h, b));
    assert(last_close(g.drop_last()) is None);
}

pub proof fn lemma_is_ending(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        broken(h, cfg, l, a, false, tls::codes::ALERT_UNEXPECTED_MESSAGE),
    ensures
        ending(h, cfg, l, a),
{
    assert(must_close(h, cfg, l, a));
}

/// With no packet sent, none waits for its acknowledgment.
proof fn lemma_none_sent(h: Seq<Ev>, a: Seq<Act>)
    requires
        pkts(h, a).len() == 0,
    ensures
        forall|k: PacketKind| #[trigger] sent_since_ack(h, a, k) == 0,
        count_of(pkts(h, a), PacketKind::OneRtt) == 0,
        1 < pow2(31),
{
    vstd::arithmetic::power2::lemma2_to64();
    assert forall|k: PacketKind| #[trigger] sent_since_ack(h, a, k) == 0 by {
        pkts(h, a).lemma_filter_len(|x: Pkt| x.k == k && forall|n: u64| #[trigger] is_acked(a, k, n) ==> n < x.pn);
    }
}

/// Nor did we close it.
proof fn lemma_not_closed(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() == 2,
        a[0] is Opened,
        a[1] is Tls,
    ensures
        closed_by_us(h, a) is None,
{
    let b = a.drop_last();
    assert(b.last() == a[0]);
    assert(closed_by_us(h, b.drop_last()) is None);
    assert(closed_by_us(h, b) is None);
}

#[verifier::spinoff_prover]
proof fn lemma_alert_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        alert_first(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        a.len() == 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
        ps == Seq::empty().push(b_close(pool, p.scid)),
        gens == Seq::empty().push(0nat),
    ensures
        sent_allowed(h, cfg, l, a, 4, ps, gens),
        ending(h, cfg, l, a),
{
    lemma_alert_stops(h, cfg, l, a, ch);
    lemma_alert_owed(h, cfg, l, a);
    lemma_is_ending(h, cfg, l, a);
    lemma_alert_only(h, cfg, l, a, p, ch);
    lemma_not_closed(h, a);
    lemma_alert_tp(h, cfg, l, p, ch, read, pool, from, d, w);
    lemma_alert_fits(h, cfg, l, a, p, ch, pool, read, from, ps, gens);
    lemma_alert_fresh(h, cfg, l, pool, p.scid);
    lemma_alert_path(h, cfg, l, a, p, ch, read, from, d);
    lemma_nothing_out(h, a);
    lemma_close_shape(pool, p.scid);
    lemma_alert_bytes(h, cfg, l, a, p, pool, w, ps, gens);
    lemma_alert_sizes(h, cfg, l, a, ps, gens, from, read, w);
}

/// The bytes of the close, and how many.
#[verifier::spinoff_prover]
proof fn lemma_alert_bytes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, pool: Seq<u8>, w: Seq<u8>, ps: Seq<SpecOutPacket>,
    gens: Seq<nat>)
    requires
        sealed_as(w, pool, p),
        pool.len() == crate::io::RAND_POOL,
        p.scid.len() == 0,
        l.odcid == p.dcid,
        ps == Seq::empty().push(b_close(pool, p.scid)),
        gens == Seq::empty().push(0nat),
    ensures
        w == wire(h, cfg, l, a, ps, gens),
        w.len() <= 100,
{
    lemma_close_shape(pool, p.scid);
    quic::protect::lemma_rfc_protect_g_len(ps[0], rfc_initial_keys(p.dcid).tx, false);
    lemma_alert_wire(h, cfg, l, a, ps, gens, p.dcid);
    reveal(sealed_as);
}

proof fn lemma_alert_wire(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>, odcid: Seq<u8>)
    requires
        ps.len() == 1 && ps[0].kind is Initial,
        gens.len() == 1 && gens[0] == 0,
        l.odcid == odcid,
    ensures
        wire(h, cfg, l, a, ps, gens) == rfc_protect_g(ps[0], rfc_initial_keys(odcid).tx, false),
{
    assert(wire(h, cfg, l, a, ps.drop_last(), gens.drop_last()) =~= Seq::<u8>::empty());
    assert(Seq::<u8>::empty() + rfc_protect_g(ps[0], rfc_initial_keys(odcid).tx, false) =~= rfc_protect_g(ps[0], rfc_initial_keys(odcid).tx, false));
}

proof fn lemma_alert_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>, from: Addr, read: u64)
    requires
        ps.len() == 1,
        packet_allowed(h, cfg, l, a, read, from, ps, gens, 0),
    ensures
        fits(h, cfg, l, a, read, from, ps, gens),
{
    reveal(fits);
    assert forall|j: int| 0 <= j < ps.len() implies packet_allowed(h, cfg, l, a, read, from, ps, #[trigger] gens_at(gens, j), j) by {
        assert(j == 0);
    }
}

proof fn lemma_alert_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, ps: Seq<SpecOutPacket>)
    requires
        ps.len() == 1,
        ps[0].frames.len() == 1 && ps[0].frames[0] is ConnectionClose,
        !eliciting(ps[0].frames),
        ps[0].padding == 0,
        fresh_ok(h, cfg, l, 4, ps[0]),
    ensures
        forall|i: int, t: u64, to: Addr| 0 <= i < ps.len() ==> !(#[trigger] pkt_of(t, to, ps[i])).counts,
        forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, cfg, l, 4, #[trigger] ps[j]),
        forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames),
        forall|i: int, j: int| #![trigger ps[i].frames[j]] 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> ps[i].frames[j] is ConnectionClose,
{
}

proof fn lemma_alert_from(h: Seq<Ev>, a: Seq<Act>, from: Addr)
    requires
        a.len() == 2,
        a[0] matches Act::Opened { at, .. } && at == 3 && ev_peer(h[3]) == from,
        a[1] matches Act::Tls { rand, .. } && rand == 2,
    ensures
        forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], 4),
        exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == from || a[i] is Refused
            && ev_peer(h[a[i]->Refused_at]) == from),
{
    assert(a[0] is Opened);
}

/// `fits`, read. A `reveal` in the proof below would cost it a case split on every definition in reach.
proof fn lemma_fits_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        fits(h, cfg, l, a, now, to, ps, gens),
    ensures
        forall|j: int| 0 <= j < ps.len() ==> packet_allowed(h, cfg, l, a, now, to, ps, #[trigger] gens_at(gens, j), j),
{
    reveal(fits);
}

/// `sent_allowed` of a datagram `h[4]` that holds closes only, clause by clause.
#[verifier::spinoff_prover]
proof fn lemma_sent_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        h.len() >= 5 && h[4] is Sent && ev_now(h[4]) == time_of(h, a),
        ps.len() == 1 && gens.len() == 1,
        ev_data(h[4]) == wire(h, cfg, l, a, ps, gens),
        ev_data(h[4]).len() <= 100,
        their_tp(tls(h, cfg, l, a).1).max_udp_payload_size >= 1200,
        forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], 4),
        fits(h, cfg, l, a, ev_now(h[4]), ev_peer(h[4]), ps, gens),
        forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, cfg, l, 4, #[trigger] ps[j]),
        a.len() > 0 && a[0] is Opened && ev_peer(h[a[0]->Opened_at]) == ev_peer(h[4]),
        current_path(h, cfg, l, a) == ev_peer(h[4]),
        forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames),
        forall|i: int, j: int| #![trigger ps[i].frames[j]] 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> ps[i].frames[j] is ConnectionClose,
        amp_ok(h, cfg, l, a, 4),
        !closed_by_them(h, a),
        closed_by_us(h, a) is None,
        !was_reset(a),
        !spent(h, cfg, l, a),
        ending(h, cfg, l, a),
        forall|i: int, t: u64, to: Addr| 0 <= i < ps.len() ==> !(#[trigger] pkt_of(t, to, ps[i])).counts,
    ensures
        sent_allowed(h, cfg, l, a, 4, ps, gens),
{
    hide(wire);
    let (now, to) = (ev_now(h[4]), ev_peer(h[4]));
    lemma_fits_open(h, cfg, l, a, now, to, ps, gens);
    assert(!exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames));
    assert(!exists|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(now, to, ps[i])).counts);
    assert(!exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse));
}

/// `sent_allowed`, from its parts.
#[verifier::spinoff_prover]
proof fn lemma_alert_sizes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>, from: Addr, read: u64,
    w: Seq<u8>)
    requires
        h.len() >= 5 && h[4] == (Ev::Sent { now: read, to: from, bytes: w, ok: true }),
        a.len() == 2,
        a[0] matches Act::Opened { at, .. } && at == 3 && ev_peer(h[3]) == from,
        a[1] matches Act::Tls { rand, .. } && rand == 2,
        ps.len() == 1 && gens.len() == 1,
        ps[0].frames.len() == 1 && ps[0].frames[0] is ConnectionClose,
        !eliciting(ps[0].frames),
        ps[0].padding == 0,
        ending(h, cfg, l, a),
        time_of(h, a) == read,
        w == wire(h, cfg, l, a, ps, gens),
        w.len() <= 100,
        fits(h, cfg, l, a, read, from, ps, gens),
        fresh_ok(h, cfg, l, 4, ps[0]),
        tls(h, cfg, l, a).1.len() == 0,
        current_path(h, cfg, l, a) == from,
        bytes_to(h, a, from) == 0,
        bytes_from(h, cfg, l, 4, from) >= 1200,
        bytes_for(h, l, 4, from) >= 1200,
        !closed_by_them(h, a),
        closed_by_us(h, a) is None,
        !was_reset(a),
        !spent(h, cfg, l, a),
    ensures
        sent_allowed(h, cfg, l, a, 4, ps, gens),
{
    lemma_alert_one(h, cfg, l, ps);
    lemma_alert_from(h, a, from);
    assert(their_tp(tls(h, cfg, l, a).1) == quic::tp::spec_default_tp());
    lemma_sent_parts(h, cfg, l, a, ps, gens);
}

// ---------------------------------------------------------------------------------------------------------------------
// The whole account
// ---------------------------------------------------------------------------------------------------------------------

proof fn lemma_alert_tokens(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, pool: Seq<u8>)
    requires
        l == b_life(cfg, p, ch, pool),
        h.len() == 5 && h[1] is Clock && h[2] == (Ev::Rand { bytes: two_pools(pool) }),
        pool.len() == crate::io::RAND_POOL,
        rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(b_params(cfg, pool, p.dcid)),
    ensures
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
{
    let a = l.acts;
    let b = a.drop_last();
    lemma_nothing_out(h, b);
    let s = frames_out(h, a);
    let ps = Seq::<SpecOutPacket>::empty().push(b_close(pool, p.scid));
    assert(a.last() == (Act::Sent { at: 4, ps, gens: Seq::empty().push(0) }));
    assert(frames_of(ev_now(h[4]), ev_peer(h[4]), ps.drop_last()).len() == 0);
    assert(s.len() == 1 && s[0].f is ConnectionClose);
    lemma_turn_draw(h);
    assert(cand_off(0) == 0);
    lemma_drawn_two(h, 5, Use::Id, pool, 2, 0);
    lemma_first_given(h, cfg, l, pool, p.dcid);
}

/// A life that gave no NEW_CONNECTION_ID frame gave the ID and the token of its transport parameters alone.
pub proof fn lemma_first_given(h: Seq<Ev>, cfg: SpecConfig, l: Life, pool: Seq<u8>, odcid: Seq<u8>)
    requires
        pool.len() == crate::io::RAND_POOL,
        rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(b_params(cfg, pool, odcid)),
        forall|i: int| 0 <= i < frames_out(h, l.acts).len() ==> !((#[trigger] frames_out(h, l.acts)[i]).f is NewConnectionId),
        l.ids == IMap::<u64, (int, int)>::empty().insert(0, (2, crate::io::RAND_POOL as int)),
        drawn_at(h, h.len() as int, Use::Id, pool.subrange(0, 8), 2, crate::io::RAND_POOL + 0),
    ensures
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
{
    let c0 = pool.subrange(0, 8);
    let w: (int, int) = (2, crate::io::RAND_POOL as int);
    assert(l.ids[0] == w);
    assert(drawn_at(h, h.len() as int, Use::Id, c0, w.0, w.1));
    assert(id_made_at(h, c0, w));
    assert forall|cid: Seq<u8>, x: Seq<u8>| #[trigger] token_given(h, l, cid, x) implies cid == c0 && x == rfc_reset_token(cfg.reset_key, c0) by {}
    assert forall|seq: u64, c: Seq<u8>| #[trigger] id_given(h, l, seq, c) implies seq == 0 && c == c0 by {}
}

pub proof fn lemma_alert_act_0(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>, n: nat)
    requires
        alert_first(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
    ensures
        act_fine(h, cfg, l, l.acts.take(0), l.acts[0]),
{
    lemma_hello_act(h, cfg, l, l.acts.take(0), p, read, from, d, n);
}

pub proof fn lemma_alert_act_1(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>, n: nat)
    requires
        alert_first(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
    ensures
        act_fine(h, cfg, l, l.acts.take(1), l.acts[1]),
{
    lemma_tls_act(h, cfg, l, l.acts.take(1), p, ch);
}

proof fn lemma_tls_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>)
    requires
        a.len() == 1,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        h.len() > 2 && h[1] is Clock && h[2] is Rand,
        ch.len() == 241,
        p.kind is Initial,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
    ensures
        act_fine(h, cfg, l, a, Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
{
    lemma_alert_fed(h, a, p, ch);
    assert(tls(h, cfg, l, a.drop_last()).1.len() == 0);
    assert(tls(h, cfg, l, a).1.len() == 0);
    lemma_step(h, cfg, l, a, Act::Tls { level: Level::Initial, data: ch, rand: 2 });
}

pub proof fn lemma_alert_act_2(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>, n: nat)
    requires
        alert_first(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
    ensures
        act_fine(h, cfg, l, l.acts.take(2), l.acts[2]),
{
    let a = l.acts;
    assert(a.take(2).last() == a[1]);
    lemma_alert_sent(h, cfg, l, a.take(2), p, ch, read, pool, from, d, w, a[2]->Sent_ps, a[2]->Sent_gens);
    lemma_step(h, cfg, l, a.take(2), a[2]);
}

proof fn lemma_alert_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>, n: nat)
    requires
        alerted(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
    ensures
        acts_fine(h, cfg, l),
{
    let a = l.acts;
    lemma_alert_act_0(h, cfg, l, p, ch, read, pool, from, d, w, n);
    lemma_alert_act_1(h, cfg, l, p, ch, read, pool, from, d, w, n);
    lemma_alert_act_2(h, cfg, l, p, ch, read, pool, from, d, w, n);
    reveal(acts_fine);
    assert forall|i: int| 0 <= i < a.len() implies act_fine(h, cfg, l, a.take(i), #[trigger] a[i]) by {
        assert(i == 0 || i == 1 || i == 2);
    }
}

proof fn lemma_step_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, level: Level, data: Seq<u8>, rand: int)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        tls_ok(h, a, level, data, rand) && !level_over(h, cfg, l, a, level),
    ensures
        act_fine(h, cfg, l, a, Act::Tls { level, data, rand }),
{
    reveal(act_fine);
}

proof fn lemma_step_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        sent_allowed(h, cfg, l, a, at, ps, gens) && ending(h, cfg, l, a),
    ensures
        act_fine(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    hide(sent_allowed);
    reveal(act_fine);
}

pub proof fn lemma_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        x matches Act::Tls { level, data, rand } ==> tls_ok(h, a, level, data, rand) && !level_over(h, cfg, l, a, level),
        x matches Act::Sent { at, ps, gens } ==> sent_allowed(h, cfg, l, a, at, ps, gens) && ending(h, cfg, l, a),
        x is Tls || x is Sent,
    ensures
        act_fine(h, cfg, l, a, x),
{
    match x {
        Act::Tls { level, data, rand } => lemma_step_tls(h, cfg, l, a, level, data, rand),
        Act::Sent { at, ps, gens } => lemma_step_sent(h, cfg, l, a, at, ps, gens),
        _ => {},
    }
}

proof fn lemma_alert_ticks(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>)
    requires
        alerted(h, cfg, l, p, ch, read, pool, from, d, w),
    ensures
        tick_of(h, 3) == 1,
        one_clock(h),
        clocks(h).len() == 1,
        born(l) == 3,
        forall|at: int| #[trigger] until_tick(l, at) is None,
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Clock ==> at == 1,
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at == 3,
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> at == 4,
{
    reveal_with_fuel(tick_of, 5);
    reveal_with_fuel(clocks, 6);
    assert(tick_of(h, 0) == 0 && tick_of(h, 3) == 1 && tick_of(h, 4) == 1);
    assert forall|at: int| 0 <= at < h.len() implies #[trigger] clock_ok(h, at) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4);
    }
    assert forall|at: int| 0 <= at < h.len() implies (#[trigger] h[at] is Clock ==> at == 1) && (h[at] is Recv ==> at == 3) && (h[at] is Sent ==> at
        == 4) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4);
    }
    assert(l.acts[0] is Opened && l.acts[1] is Tls && l.acts[2] is Sent);
}

proof fn lemma_alert_life(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() == 3,
        forall|i: int| 0 <= i < l.acts.len() ==> !((#[trigger] l.acts[i]) is Tick),
        tokens_fine(h, cfg, l),
        !l.out.contains_key(3),
        forall|i: int| 0 <= i < l.acts.len() ==> !((#[trigger] l.acts[i]) is Refused),
        born(l) == 3,
        acts_fine(h, cfg, l),
        forall|at: int| #[trigger] until_tick(l, at) is None,
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Clock ==> at == 1,
    ensures
        life_fine(h, cfg, l),
{
    hide(act_ok);
    reveal(refused_live);
    reveal(life_fine);
    reveal(acts_fine);
    reveal(act_fine);
    reveal(tokens_fine);
}

/// The conjuncts of `accounts` make it.
proof fn lemma_accounts_made(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        accounts_proved(h, cfg, ls),
        recovery_proved(h, cfg, ls),
        forall|j: int| 0 <= j < ls.len() ==> life_ok(h, cfg, #[trigger] ls[j]),
        ls.len() == 1,
        forall|j: int, m: int, n: int, d: Duty| 0 <= j < ls.len() ==> #[trigger] moves(h, cfg, ls, j, m, n, d),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at) && answered_ok(h, cfg, ls, at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> retry_first(h, cfg, ls, at),
        born_turns(h, cfg, ls),
    ensures
        accounts(h, cfg, ls),
{
}

/// Each datagram received was answered, and began what it had to. (Opaque: instantiated in the caller it took the budget.)
#[verifier::opaque]
spec fn all_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at)
}

/// The clauses proved of the server's own lives, of this one.
proof fn lemma_alert_proved(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_fine(h, cfg, l),
        l.acts.len() == 3 && takes(l.acts[2], 4),
        forall|i: int| 0 <= i < l.acts.len() ==> !(#[trigger] l.acts[i] is Pto),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        h.len() > 0 && h[0] == (Ev::Start { cfg }),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> at == 4,
        all_heard(h, cfg, ls),
        woken_by(h, cfg, l),
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts_proved(h, cfg, ls),
        recovery_proved(h, cfg, ls),
{
    hide(life_ok);
    reveal(life_fine);
    reveal(all_heard);
    crate::critic::get::whole::lemma_proved_is(h, cfg, l, ls);
}

/// What the history's one datagram and one send ask of the turns.
proof fn lemma_alert_turns(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        takes(l.acts[2], 4) && l.acts.len() == 3,
        received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at == 3,
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> at == 4,
        born(l) == 3,
    ensures
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at) && answered_ok(h, cfg, ls, at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> retry_first(h, cfg, ls, at),
        born_turns(h, cfg, ls),
{
    assert(sent_by_life(ls, 4)) by {
        assert(takes(ls[0].acts[2], 4));
    }
    crate::critic::begun::lemma_turn_last(h, cfg, ls);
}

/// The whole history is accounted for: its one connection is, and it sent the one datagram.
#[verifier::spinoff_prover]
proof fn lemma_alert_accounts(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_fine(h, cfg, l),
        l.acts.len() == 3 && takes(l.acts[2], 4),
        forall|i: int| 0 <= i < l.acts.len() ==> !(#[trigger] l.acts[i] is Pto),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        clocks(h).len() == 1,
        h.len() == 5 && h[1] is Clock && h[2] is Rand && h[3] is Recv,
        received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3),
        h.len() > 0 && h[0] == (Ev::Start { cfg }),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at == 3,
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> at == 4,
        woken_by(h, cfg, l),
        born(l) == 3,
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts(h, cfg, ls),
{
    hide(life_ok);
    reveal(life_fine);
    lemma_alone(h, cfg, ls);
    crate::critic::begun::lemma_received_begun(h, cfg, ls, 3);
    assert(all_heard(h, cfg, ls)) by {
        reveal(all_heard);
    }
    lemma_alert_proved(h, cfg, l, ls);
    lemma_alert_turns(h, cfg, l, ls);
    lemma_accounts_made(h, cfg, ls);
}

proof fn lemma_alert_drawn(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>)
    requires
        alerted(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
    ensures
        tokens_fine(h, cfg, l),
{
    reveal(tokens_fine);
    lemma_alert_tp(h, cfg, l, p, ch, read, pool, from, d, w);
    lemma_alert_tokens(h, cfg, l, p, ch, pool);
}

proof fn lemma_alert_lives(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>, n: nat)
    requires
        alerted(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
    ensures
        life_fine(h, cfg, l),
        l.acts.len() == 3,
        takes(l.acts[2], 4),
{
    lemma_alert_acts(h, cfg, l, p, ch, read, pool, from, d, w, n);
    lemma_alert_drawn(h, cfg, l, p, ch, read, pool, from, d, w);
    lemma_alert_ticks(h, cfg, l, p, ch, read, pool, from, d, w);
    lemma_alert_life(h, cfg, l);
}

pub proof fn lemma_alert_taken_up(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, d: Seq<u8>, p: SpecPlain)
    requires
        ls.len() == 1 && ls[0] == l,
        l.acts.len() > 0,
        born(l) == 3,
        forall|at: int| #[trigger] until_tick(l, at) is None,
        ev_data(h[3]) == d,
        plain_header(d, p),
        crate::critic::hello::first_whole(h, cfg, ls[0], 3),
    ensures
        received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3),
{
    lemma_no_name(h, cfg, ls, 3);
    assert(born(ls[0]) == 3);
    lemma_received_by_birth(h, cfg, ls, 3);
}

proof fn lemma_alert_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>, n: nat)
    requires
        alerted(h, cfg, l, p, ch, read, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
        ls.len() == 1 && ls[0] == l,
    ensures
        accounts(h, cfg, ls),
{
    lemma_alert_lives(h, cfg, l, p, ch, read, pool, from, d, w, n);
    lemma_alert_ticks(h, cfg, l, p, ch, read, pool, from, d, w);
    crate::critic::get::opens::lemma_first_whole(h, cfg, l, 3, d, p, n);
    lemma_alert_taken_up(h, cfg, ls, l, d, p);
    assert(close_last(l)) by {
        assert(l.acts == b_acts(p, ch, pool));
        assert(l.acts[0] is Opened && l.acts[1] is Tls);
        crate::critic::shut::lemma_one_datagram(l, 2);
    }
    assert(crate::critic::first::only_hello(l)) by {
        assert(l.acts == b_acts(p, ch, pool));
        assert(l.acts[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }) && l.acts[1] is Tls && l.acts[2] is Sent);
    }
    crate::critic::first::lemma_hello_first(h, cfg, l);
    assert forall|i: int| 0 <= i < l.acts.len() implies !(#[trigger] l.acts[i] is Pto) by {
        assert(l.acts == b_acts(p, ch, pool));
        assert(i == 0 || i == 1 || i == 2);
        assert(l.acts[0] is Opened && l.acts[1] is Tls && l.acts[2] is Sent);
    }
    crate::critic::slept::lemma_no_wait(h, cfg, l);
    assert(gone_known(h, cfg, l) && gone_waited(h, cfg, l) && gone_kept(h, cfg, l) && gone_took(h, cfg, l));
    crate::critic::asked::lemma_flat_spun(l);
    crate::critic::asked::lemma_never_reset(l);
    lemma_alert_accounts(h, cfg, l, ls);
}

/// The master's account accepts the server that answers Appendix A.2's packet, filled with 241 bytes that begin no ClientHello,
/// with the alert.
pub proof fn lemma_good_alert(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ch: Seq<u8>)
    requires
        read < crate::io::CLOCK_END,
        ch.len() == 241,
        ch[0] != tls::codes::HT_CLIENT_HELLO,
        pool.len() == crate::io::RAND_POOL,
        server_tp_wf(b_params(cfg, pool, a_dcid())),
    ensures
        accounts(b_run(cfg, read, pool, from, a_plain(ch), a_datagram(ch)), cfg, Seq::empty().push(b_life(cfg, a_plain(ch), ch, pool))),
{
    lemma_a_facts(ch);
    lemma_a_size(ch);
    lemma_a_opens_to(ch);
    lemma_a_plain_header(ch);
    lemma_good_alert_to(cfg, read, pool, from, a_datagram(ch), a_plain(ch), ch, 1200);
}

#[verifier::spinoff_prover]
pub proof fn lemma_a_plain_header(ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        plain_header(a_datagram(ch), a_plain(ch)),
{
    let keys = Seq::new(3, |i: int| if i == 0 { Some(rfc_initial_keys(a_dcid())) } else { None::<quic::aead::SpecKeyPair> });
    let lg = Seq::new(3, |i: int| None::<u64>);
    lemma_a_opens(ch, keys, lg);
    lemma_plain_header(a_datagram(ch), keys, lg, a_plain(ch), 1200);
}

pub proof fn lemma_b_sealed(pool: Seq<u8>, p: SpecPlain)
    ensures
        sealed_as(rfc_protect_g(b_close(pool, p.scid), rfc_initial_keys(p.dcid).tx, false), pool, p),
{
    reveal(sealed_as);
}

proof fn lemma_b_alerted(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, p: SpecPlain, ch: Seq<u8>, w: Seq<u8>)
    requires
        read < crate::io::CLOCK_END,
        ch.len() == 241,
        ch[0] != tls::codes::HT_CLIENT_HELLO,
        pool.len() == crate::io::RAND_POOL,
        d.len() == 1200,
        p.kind is Initial && p.dcid.len() == 8 && p.scid.len() == 0,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        server_tp_wf(b_params(cfg, pool, p.dcid)),
    ensures
        alerted(answered_run(cfg, read, pool, from, d, w), cfg, b_life(cfg, p, ch, pool), p, ch, read, pool, from, d, w),
{
}

#[verifier::spinoff_prover]
proof fn lemma_good_alert_to(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, p: SpecPlain, ch: Seq<u8>, n: nat)
    requires
        read < crate::io::CLOCK_END,
        ch.len() == 241,
        ch[0] != tls::codes::HT_CLIENT_HELLO,
        pool.len() == crate::io::RAND_POOL,
        d.len() == 1200,
        p.kind is Initial && p.dcid.len() == 8 && p.scid.len() == 0,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        server_tp_wf(b_params(cfg, pool, p.dcid)),
        plain_header(d, p),
        opens_to(d, p.dcid, p, n),
    ensures
        accounts(b_run(cfg, read, pool, from, p, d), cfg, Seq::empty().push(b_life(cfg, p, ch, pool))),
{
    let w = rfc_protect_g(b_close(pool, p.scid), rfc_initial_keys(p.dcid).tx, false);
    let l = b_life(cfg, p, ch, pool);
    lemma_b_sealed(pool, p);
    lemma_b_alerted(cfg, read, pool, from, d, p, ch, w);
    assert(b_run(cfg, read, pool, from, p, d) == answered_run(cfg, read, pool, from, d, w));
    lemma_alert_run(b_run(cfg, read, pool, from, p, d), cfg, l, Seq::empty().push(l), p, ch, read, pool, from, d, w, n);
}

} // verus!
