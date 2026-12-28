//! A history with a Retry, accepted (docs/areas/cl-witness.md): the server boots, a client Initial without a token comes, and the server
//! asks for the address to be proved (RFC 9000 §8.1.2). No connection begins.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::alert::lemma_no_token;
#[cfg(verus_keep_ghost)]
use super::hello::{a_datagram, a_dcid, a_plain, lemma_a_opens, lemma_drawn_two, two_pools};
#[cfg(verus_keep_ghost)]
use super::runs::vn_hist;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::*;
#[cfg(verus_keep_ghost)]
use quic::codes::MIN_INITIAL_DATAGRAM;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, rfc_long_header, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_dcid, rfc_version_negotiation};

verus! {

/// The Retry to the Initial `d` from `from`, read at `read`: its connection ID is the first the turn drew.
#[verifier::opaque]
pub open spec fn retry_for(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>) -> Seq<u8> {
    let (dcid, scid, _) = initial_of(d)->Some_0;
    let e = (retry_stamp(read) + retry_ttl_us()) as u64;
    rfc_retry_packet(scid, pool.subrange(0, 8), retry_token(cfg.retry_key, e, from.b@, dcid), dcid)
}

#[verifier::opaque]
pub open spec fn retry_run(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>) -> Seq<Ev> {
    vn_hist(cfg, read, two_pools(pool), from, ok, d, retry_for(cfg, read, pool, from, d))
}

/// A client's first Initial: 1200 bytes, no token, and not the ID the server draws next. Every datagram a client begins with is one,
/// but for a draw that hits its ID.
pub open spec fn first_initial(d: Seq<u8>, pool: Seq<u8>) -> bool {
    &&& d.len() >= MIN_INITIAL_DATAGRAM
    &&& initial_of(d) matches Some((dcid, _, tok)) && tok.len() == 0 && dcid != pool.subrange(0, 8)
}

/// An Initial of our version is neither an unknown version nor a packet that is owed a Stateless Reset.
pub proof fn lemma_initial_is(d: Seq<u8>)
    requires
        initial_of(d) is Some,
        d.len() > 0,
    ensures
        rfc_version_negotiation(d) is None,
        rfc_reset_dcid(d) is None,
        !(rfc_header(d, quic::cid::LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
{
    let x = rfc_long_header(d);
    assert(x is Some && x->Some_0 is Long);
}

/// One turn: the clock was read once.
pub open spec fn one_turn(h: Seq<Ev>) -> bool {
    h.len() == 5 && first_turn(h)
}

/// The history begins with that turn.
pub open spec fn first_turn(h: Seq<Ev>) -> bool {
    h.len() >= 5 && h[0] is Start && h[1] is Clock && h[2] is Rand && h[3] is Recv && h[4] is Sent
}

proof fn lemma_one_turn(h: Seq<Ev>)
    requires
        first_turn(h),
    ensures
        tick_of(h, 0) == 0 && tick_of(h, 1) == 1 && tick_of(h, 2) == 1 && tick_of(h, 3) == 1 && tick_of(h, 4) == 1,
{
    reveal_with_fuel(tick_of, 5);
}

/// The ID is of this turn's draw.
proof fn lemma_id_now(h: Seq<Ev>, pool: Seq<u8>)
    requires
        first_turn(h),
        h[2] == (Ev::Rand { bytes: two_pools(pool) }),
        pool.len() == crate::io::RAND_POOL,
    ensures
        drawn_now(h, 4, Use::Id, pool.subrange(0, 8)),
{
    lemma_one_turn(h);
    assert(cand_off(0) == 0);
    lemma_drawn_two(h, 4, Use::Id, pool, 2, 0);
}

proof fn lemma_tokenless(h: Seq<Ev>, cfg: SpecConfig, at: int)
    requires
        initial_of(ev_data(h[at])) matches Some((_, _, tok)) && tok.len() == 0,
    ensures
        token_in(h, cfg, at) is NotOurs,
{
    lemma_no_token(cfg.retry_key, initial_of(ev_data(h[at]))->Some_0.2, ev_peer(h[at]).b@, ev_now(h[at]));
}

pub proof fn lemma_retry_events(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>)
    ensures
        ({
            let h = retry_run(cfg, read, pool, from, ok, d);
            &&& one_turn(h)
            &&& h[0] == (Ev::Start { cfg })
            &&& h[1] == (Ev::Clock { read, now: read, slept: None })
            &&& h[2] == (Ev::Rand { bytes: two_pools(pool) })
            &&& h[3] == (Ev::Recv { now: read, from, bytes: d })
            &&& h[4] == (Ev::Sent { now: read, to: from, bytes: retry_for(cfg, read, pool, from, d), ok })
        }),
{
    reveal(retry_run);
}

/// The length of any Retry packet.
proof fn lemma_retry_len(dcid: Seq<u8>, scid: Seq<u8>, tok: Seq<u8>, od: Seq<u8>)
    ensures
        rfc_retry_packet(dcid, scid, tok, od).len() == 23 + dcid.len() + scid.len() + tok.len(),
{
    let h = retry_head(dcid, scid, tok);
    quic::aead::lemma_gcm_open_seal(retry_key(), retry_nonce(), lv(od) + h, Seq::empty());
}

pub proof fn lemma_token_len(key: Seq<u8>, e: u64, addr: Seq<u8>, od: Seq<u8>)
    ensures
        retry_token(key, e, addr, od).len() == 42 + addr.len() + od.len(),
{
    quic::admission::lemma_mac_len(key, retry_mac_input(e, addr, od));
}

/// Its connection IDs are at most 20 bytes (RFC 9000 §17.2).
pub proof fn lemma_ids_short(d: Seq<u8>)
    ensures
        initial_of(d) matches Some((dcid, scid, _)) ==> dcid.len() <= 20 && scid.len() <= 20,
{
}

/// A Retry is at most 132 bytes, so it is never more than came (RFC 9000 §8.1).
proof fn lemma_retry_short(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>)
    requires
        pool.len() == crate::io::RAND_POOL,
        initial_of(d) is Some,
    ensures
        retry_for(cfg, read, pool, from, d).len() <= 132,
{
    reveal(retry_for);
    let (dcid, scid, _) = initial_of(d)->Some_0;
    let e = (retry_stamp(read) + retry_ttl_us()) as u64;
    lemma_ids_short(d);
    lemma_token_len(cfg.retry_key, e, from.b@, dcid);
    lemma_retry_len(scid, pool.subrange(0, 8), retry_token(cfg.retry_key, e, from.b@, dcid), dcid);
}

/// The Retry is one the server may send.
pub proof fn lemma_retry_is_made(h: Seq<Ev>, cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>)
    requires
        pool.len() == crate::io::RAND_POOL,
        first_initial(d, pool),
        first_turn(h),
        h[2] == (Ev::Rand { bytes: two_pools(pool) }),
        h[3] == (Ev::Recv { now: read, from, bytes: d }),
        ev_peer(h[4]) == from && ev_now(h[4]) == read && ev_data(h[4]) == retry_for(cfg, read, pool, from, d),
    ensures
        retry_made(h, cfg, 4),
{
    lemma_id_now(h, pool);
    lemma_tokenless(h, cfg, 3);
    lemma_retry_short(cfg, read, pool, from, d);
    reveal(retry_for);
}

/// An Initial is owed no Version Negotiation and no Stateless Reset.
#[verifier::spinoff_prover]
proof fn lemma_initial_unanswered(h: Seq<Ev>, cfg: SpecConfig)
    requires
        initial_of(ev_data(h[3])) is Some && ev_data(h[3]).len() > 0,
    ensures
        answered_ok(h, cfg, Seq::empty(), 3),
{
    lemma_initial_is(ev_data(h[3]));
    crate::critic::hello::lemma_no_name(h, cfg, Seq::empty(), 3);
    crate::critic::answers::lemma_no_answer(h, cfg, Seq::empty(), 3);
}

/// The Initial is answered.
#[verifier::spinoff_prover]
proof fn lemma_initial_received(h: Seq<Ev>, cfg: SpecConfig)
    requires
        h.len() == 5,
        h[3] is Recv && initial_of(ev_data(h[3])) is Some && ev_data(h[3]).len() > 0,
        h[4] is Sent,
        retry_made(h, cfg, 4),
    ensures
        received_ok(h, cfg, Seq::empty(), 3) && answered_ok(h, cfg, Seq::empty(), 3),
{
    lemma_initial_is(ev_data(h[3]));
    lemma_initial_unanswered(h, cfg);
    assert(retry_ok(h, cfg, Seq::empty(), 4));
}

/// The one turn read the clock once, and its datagrams have that time.
proof fn lemma_turn_timed(h: Seq<Ev>, read: u64)
    requires
        read < u64::MAX,
        one_turn(h),
        h[1] == (Ev::Clock { read, now: read, slept: None }),
        ev_now(h[3]) == read && ev_now(h[4]) == read,
    ensures
        one_clock(h),
{
    lemma_one_turn(h);
    assert forall|at: int| 0 <= at < h.len() implies #[trigger] clock_ok(h, at) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4);
    }
}

/// It is the one Retry of its turn, and no connection begins there.
proof fn lemma_only_retry(h: Seq<Ev>)
    requires
        one_turn(h),
    ensures
        retry_once(h, Seq::empty(), 4),
{
    reveal(retry_once);
    assert forall|b: int| 0 < b < 4 implies !(#[trigger] h[b] is Sent) by {
        assert(b == 1 || b == 2 || b == 3);
    }
}

/// With no connection, the account is the clock, the datagram that came and its answer.
proof fn lemma_no_life(h: Seq<Ev>, cfg: SpecConfig)
    requires
        one_turn(h),
        h[0] == (Ev::Start { cfg }),
        one_clock(h),
        received_ok(h, cfg, Seq::empty(), 3) && answered_ok(h, cfg, Seq::empty(), 3),
        retry_made(h, cfg, 4),
    ensures
        accounts(h, cfg, Seq::empty()),
{
    let ls = Seq::<Life>::empty();
    lemma_only_retry(h);
    crate::critic::begun::lemma_received_begun(h, cfg, ls, 3);
    crate::critic::begun::lemma_turn_none(h, cfg, ls);
    assert(sent_for(h, cfg, ls, 4) && retry_first(h, cfg, ls, 4));
    assert forall|at: int| 0 <= at < h.len() implies (#[trigger] h[at] is Recv ==> at == 3) && (h[at] is Sent ==> at == 4) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4);
    }
}

/// The Initial of RFC 9001 Appendix A.2 is such a one, whatever ClientHello it brings.
#[verifier::spinoff_prover]
pub proof fn lemma_a_is_first(ch: Seq<u8>, pool: Seq<u8>)
    requires
        ch.len() == 241,
        pool.subrange(0, 8) != a_dcid(),
    ensures
        first_initial(a_datagram(ch), pool),
{
    let d = a_datagram(ch);
    let keys = Seq::new(3, |i: int| if i == 0 { Some(quictls::keys::rfc_initial_keys(a_dcid())) } else { None::<quic::aead::SpecKeyPair> });
    let lg = Seq::new(3, |i: int| None::<u64>);
    lemma_a_opens(ch, keys, lg);
    lemma_initial_opened(d, keys, lg, a_plain(ch), 1200);
}

/// What opens as an Initial has an Initial's header, with the ID and the token it opened to.
proof fn lemma_initial_opened(d: Seq<u8>, keys: Seq<Option<quic::aead::SpecKeyPair>>, lg: Seq<Option<u64>>, p: quic::datagram::SpecPlain, n: nat)
    requires
        quic::protect::rfc_unprotect(d, keys, lg) == Ok::<(Option<quic::datagram::SpecPlain>, nat), (u64, quic::datagram::SpecPlain)>((Some(p), n)),
        p.kind is Initial,
    ensures
        initial_of(d) matches Some((dcid, _, tok)) && dcid == p.dcid && tok == p.token,
{
}

/// The run is accounted for by no connection at all.
pub proof fn lemma_master_good_retry(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>)
    requires
        read < u64::MAX,
        pool.len() == crate::io::RAND_POOL,
        first_initial(d, pool),
    ensures
        accounts(retry_run(cfg, read, pool, from, ok, d), cfg, Seq::empty()),
{
    let h = retry_run(cfg, read, pool, from, ok, d);
    lemma_retry_events(cfg, read, pool, from, ok, d);
    lemma_turn_timed(h, read);
    lemma_retry_is_made(h, cfg, read, pool, from, d);
    lemma_initial_received(h, cfg);
    lemma_no_life(h, cfg);
}

} // verus!
