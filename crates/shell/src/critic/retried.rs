//! A connection after a Retry, accepted (docs/areas/cl-witness.md, W1): the server boots, a client Initial without a token comes, the Retry
//! goes out, and in the next turn the client's second Initial, with the Retry's connection ID and token, begins the connection.
//! `lemma_retried_params`: the transport parameters it is then to send.
//!
//! That a datagram opens as the second Initial does is a premise here (`comes_back`); `get::token::lemma_comes_back` builds such a one.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::alert::{act_fine, acts_fine, lemma_opened_act, lemma_opened_fine, life_fine};
#[cfg(verus_keep_ghost)]
use super::hello::*;
#[cfg(verus_keep_ghost)]
use super::retry_run::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::admission::{lemma_mac_input_inj, lemma_mac_len};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_token;
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, server_tp_wf, spec_server_tp_bytes, SpecTp};

verus! {

/// The connection ID the client's first Initial went to.
pub open spec fn first_id(d: Seq<u8>) -> Seq<u8> {
    initial_of(d)->Some_0.0
}

/// When the token of the Retry sent at `read` expires.
pub open spec fn ends_at(read: u64) -> u64 {
    (retry_stamp(read) + retry_ttl_us()) as u64
}

/// The client comes back in time: `d2` is an Initial that opens to `p`, to the ID of the Retry and with its token.
pub open spec fn comes_back(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, read2: u64, d2: Seq<u8>, p: SpecPlain) -> bool {
    &&& d2.len() >= 1200
    &&& p.kind is Initial && p.dcid == pool.subrange(0, 8)
    &&& opens_to(d2, p.dcid, p, d2.len())
    &&& initial_of(d2) matches Some((_, _, tok)) && tok == retry_token(cfg.retry_key, ends_at(read), from.b@, first_id(d))
    &&& read <= read2 < ends_at(read) && read2 < crate::io::CLOCK_END
}

/// The two turns.
#[verifier::opaque]
pub open spec fn retried_run(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, read2: u64, pool2: Seq<u8>, d2: Seq<u8>) -> Seq<Ev> {
    retry_run(cfg, read, pool, from, ok, d).push(Ev::Clock { read: read2, now: read2, slept: None }).push(Ev::Rand { bytes: two_pools(pool2) }).push(
        Ev::Recv { now: read2, from, bytes: d2 },
    )
}

/// The connection the second Initial begins.
pub open spec fn retried_life(p: SpecPlain) -> Life {
    Life { acts: Seq::empty().push(Act::Opened { at: 7, off: 0, gen: 0, seen: 0, p }), ..a_life(p) }
}

/// The shape of the history.
pub open spec fn two_turns(h: Seq<Ev>) -> bool {
    first_turn(h) && h.len() == 8 && h[5] is Clock && h[6] is Rand && h[7] is Recv
}

proof fn lemma_events(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, read2: u64, pool2: Seq<u8>, d2: Seq<u8>)
    ensures
        ({
            let h = retried_run(cfg, read, pool, from, ok, d, read2, pool2, d2);
            &&& two_turns(h)
            &&& h[0] == (Ev::Start { cfg })
            &&& h[1] == (Ev::Clock { read, now: read, slept: None })
            &&& h[2] == (Ev::Rand { bytes: two_pools(pool) })
            &&& h[3] == (Ev::Recv { now: read, from, bytes: d })
            &&& h[4] == (Ev::Sent { now: read, to: from, bytes: retry_for(cfg, read, pool, from, d), ok })
            &&& h[5] == (Ev::Clock { read: read2, now: read2, slept: None })
            &&& h[7] == (Ev::Recv { now: read2, from, bytes: d2 })
        }),
{
    reveal(retried_run);
    lemma_retry_events(cfg, read, pool, from, ok, d);
}

proof fn lemma_ticks(h: Seq<Ev>)
    requires
        two_turns(h),
    ensures
        tick_of(h, 0) == 0 && tick_of(h, 1) == 1 && tick_of(h, 2) == 1 && tick_of(h, 3) == 1 && tick_of(h, 4) == 1,
        tick_of(h, 5) == 5 && tick_of(h, 6) == 5 && tick_of(h, 7) == 5,
{
    reveal_with_fuel(tick_of, 5);
}

/// Which event is which.
#[verifier::spinoff_prover]
proof fn lemma_which(h: Seq<Ev>)
    requires
        two_turns(h),
    ensures
        forall|at: int| 0 <= at < h.len() ==> (#[trigger] h[at] is Recv ==> at == 3 || at == 7) && (h[at] is Sent ==> at == 4) && (h[at] is Clock
            ==> at == 1 || at == 5) && !(h[at] is Stop),
{
    assert forall|at: int| 0 <= at < h.len() implies (#[trigger] h[at] is Recv ==> at == 3 || at == 7) && (h[at] is Sent ==> at == 4) && (h[at] is Clock
        ==> at == 1 || at == 5) && !(h[at] is Stop) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4 || at == 5 || at == 6 || at == 7);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_timed(h: Seq<Ev>, read: u64, read2: u64)
    requires
        read2 < crate::io::CLOCK_END,
        two_turns(h),
        read <= read2 < u64::MAX,
        h[1] == (Ev::Clock { read, now: read, slept: None }),
        h[5] == (Ev::Clock { read: read2, now: read2, slept: None }),
        ev_now(h[3]) == read && ev_now(h[4]) == read && ev_now(h[7]) == read2,
    ensures
        one_clock(h),
{
    lemma_ticks(h);
    assert forall|at: int| 0 <= at < h.len() implies #[trigger] clock_ok(h, at) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4 || at == 5 || at == 6 || at == 7);
    }
}

/// Two tokens under one key that are the same bytes say the same.
proof fn lemma_token_says(key: Seq<u8>, e: u64, a: Seq<u8>, o: Seq<u8>, e2: u64, a2: Seq<u8>, o2: Seq<u8>)
    requires
        o.len() <= 20 && o2.len() <= 20 && a.len() <= 32 && a2.len() <= 32,
        retry_token(key, e, a, o) == retry_token(key, e2, a2, o2),
    ensures
        e == e2 && a == a2 && o == o2,
{
    hide(crypto::hmac::spec_hmac_sha256);
    let (m, m2) = (retry_mac_input(e, a, o), retry_mac_input(e2, a2, o2));
    lemma_mac_len(key, m);
    lemma_mac_len(key, m2);
    let (t, t2) = (retry_token(key, e, a, o), retry_token(key, e2, a2, o2));
    assert(t.len() == m.len() + 32 && t2.len() == m2.len() + 32);
    assert(m =~= t.take(m.len() as int));
    assert(m2 =~= t2.take(m2.len() as int));
    lemma_mac_input_inj(e, a, o, e2, a2, o2);
}

/// A token of ours is good from the address it was sent to until it expires, for the ID the client chose first.
proof fn lemma_token_good(key: Seq<u8>, e: u64, a: Seq<u8>, o: Seq<u8>, now: u64)
    requires
        o.len() <= 20 && a.len() <= 32,
        now < e,
    ensures
        token_check(key, retry_token(key, e, a, o), a, now) == Token::Valid(o),
{
    let tok = retry_token(key, e, a, o);
    assert(is_token(key, tok, e, a, o));
    let (e2, a2, o2) = choose|e2: u64, a2: Seq<u8>, o2: Seq<u8>| #[trigger] is_token(key, tok, e2, a2, o2);
    assert(is_token(key, tok, e2, a2, o2));
    lemma_token_says(key, e, a, o, e2, a2, o2);
}

/// The life has begun with nothing before it, and has no clock read.
proof fn lemma_untold(l: Life, p: SpecPlain)
    requires
        l == retried_life(p),
    ensures
        born(l) == 7,
        l.acts.len() == 1,
        l.acts[0] == (Act::Opened { at: 7, off: 0, gen: 0, seen: 0, p }),
        l.acts.take(0) =~= Seq::<Act>::empty(),
        forall|at: int| #[trigger] until_tick(l, at) is None,
{
}

proof fn lemma_gave_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain)
    requires
        l == retried_life(p),
    ensures
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
{
    let a = l.acts;
    assert(frames_out(h, a).len() == 0) by {
        assert(frames_out(h, a.drop_last()).len() == 0);
    }
    let none = Seq::<u64>::empty();
    assert(!quic::tp::tp_dup(none)) by {
        reveal(quic::tp::tp_dup);
    }
    assert(rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(quic::tp::spec_default_tp()));
}

/// What the packet has to be, to be taken.
#[verifier::spinoff_prover]
proof fn lemma_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecPlain)
    requires
        0 <= at < h.len() && h[at] is Recv,
        ev_data(h[at]).len() >= 1200,
        a.len() == 0,
        p.kind is Initial && p.dcid == l.odcid,
    ensures
        taken_ok(h, cfg, l, a, at, 0, 0, 0, p),
{
    assert(a.take(0) =~= a);
    assert(nth_off(ev_data(h[at]), 0) == 0);
    assert(ours(h, l, a, l.odcid));
    lemma_first_fresh(h, cfg, l, a, p);
}

#[verifier::spinoff_prover]
proof fn lemma_at_rest(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() == 0,
        0 <= at < h.len() && h[at] is Recv,
    ensures
        settled(h, cfg, l, a),
        this_turns(h, a, at),
{
}

/// A client's Initial may begin a connection, wherever in the history it comes.
#[verifier::spinoff_prover]
pub proof fn lemma_birth_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, p: SpecPlain, d: Seq<u8>, n: nat)
    requires
        0 <= at < h.len() && h[at] is Recv,
        !stopped(h, at),
        ev_data(h[at]) == d && d.len() >= 1200,
        a.len() == 0,
        p.kind is Initial && p.dcid == l.odcid && l.odcid.len() >= 8,
        opens_to(d, l.odcid, p, n),
    ensures
        act_fine(h, cfg, l, a, Act::Opened { at, off: 0, gen: 0, seen: 0, p }),
{
    lemma_first_keys(h, cfg, l, a);
    lemma_first_opens(h, cfg, l, a, d, p, n);
    assert(a.take(0) =~= a);
    lemma_first_fresh(h, cfg, l, a, p);
    lemma_taken(h, cfg, l, a, at, p);
    lemma_opens_names(d, l.odcid, p, n);
    lemma_at_rest(h, cfg, l, a, at);
    lemma_opened_fine(h, cfg, l, a, at, 0, 0, 0, p, n);
    lemma_opened_act(h, cfg, l, a, at, 0, 0, 0, p);
}

#[verifier::spinoff_prover]
proof fn lemma_life_good(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain)
    requires
        two_turns(h),
        l == retried_life(p),
        act_fine(h, cfg, l, l.acts.take(0), l.acts[0]),
    ensures
        life_ok(h, cfg, l),
{
    lemma_gave_none(h, cfg, l, p);
    lemma_untold(l, p);
    lemma_one_act(h, cfg, l);
    lemma_which(h);
    crate::critic::get::whole::lemma_life_is(h, cfg, l);
    lemma_fine_is(h, cfg, l);
}

proof fn lemma_fine_is(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_fine(h, cfg, l),
    ensures
        life_ok(h, cfg, l),
{
    reveal(life_fine);
}

/// The connection of the second turn has no name in the first.
proof fn lemma_unnamed(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, c: Seq<u8>)
    requires
        two_turns(h),
        l == retried_life(p),
    ensures
        !names(h, cfg, l, 3, c),
{
    lemma_ticks(h);
    lemma_untold(l, p);
}

/// A datagram that a Retry answers was taken up, when no connection of its turn or before is there.
#[verifier::spinoff_prover]
pub proof fn lemma_received_by_retry(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at && at + 1 < h.len() && h[at + 1] is Sent,
        retry_ok(h, cfg, ls, at + 1),
        forall|j: int| 0 <= j < ls.len() ==> until_tick(#[trigger] ls[j], tick_of(h, at)) is None && born(ls[j]) != at,
        crate::critic::answers::version_ours(ev_data(h[at])),
        quic::stateless::rfc_reset_dcid(ev_data(h[at])) is None,
    ensures
        received_ok(h, cfg, ls, at) && answered_ok(h, cfg, ls, at),
{
    crate::critic::answers::lemma_no_answer(h, cfg, ls, at);
    crate::critic::answers::lemma_version_ours(h, cfg, ls, at);
}

/// What the header of the first Initial says.
pub proof fn lemma_first_header(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        initial_of(ev_data(h[3])) is Some && ev_data(h[3]).len() > 0,
    ensures
        crate::critic::answers::version_ours(ev_data(h[3])),
        quic::stateless::rfc_reset_dcid(ev_data(h[3])) is None,
{
    lemma_initial_is(ev_data(h[3]));
    lemma_no_name(h, cfg, ls, 3);
}

proof fn lemma_not_there(h: Seq<Ev>, ls: Seq<Life>, p: SpecPlain)
    requires
        ls.len() == 1 && ls[0] == retried_life(p),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> until_tick(#[trigger] ls[j], tick_of(h, 3)) is None && born(ls[j]) != 3,
{
    lemma_untold(ls[0], p);
}

#[verifier::spinoff_prover]
pub proof fn lemma_is_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        retry_made(h, cfg, at),
        forall|j: int, c: Seq<u8>| 0 <= j < ls.len() ==> !#[trigger] names(h, cfg, ls[j], at - 1, c),
    ensures
        retry_ok(h, cfg, ls, at),
{
}

/// Its cause, said of any Retry that is lawful and names no one.
#[verifier::spinoff_prover]
pub proof fn lemma_cause(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        retry_made(h, cfg, at),
        forall|j: int, c: Seq<u8>| 0 <= j < ls.len() ==> !#[trigger] names(h, cfg, ls[j], at - 1, c),
    ensures
        sent_for(h, cfg, ls, at),
{
    let c = dcid_retried(h, at);
    assert forall|j: int| 0 <= j < ls.len() implies !names_given(h, #[trigger] ls[j], at - 1, c) by {
        assert(!names(h, cfg, ls[j], at - 1, c));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_first_cause(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        retry_once(h, ls, at),
        forall|j: int, c: Seq<u8>| 0 <= j < ls.len() ==> !#[trigger] names(h, cfg, ls[j], at - 1, c),
    ensures
        retry_first(h, cfg, ls, at),
{
    let c = dcid_retried(h, at);
    assert forall|j: int| 0 <= j < ls.len() implies !names_first(h, cfg, #[trigger] ls[j], at - 1, c) by {
        assert(!names(h, cfg, ls[j], at - 1, c));
    }
    assert(retry_apart(h, cfg, ls, at));
}

/// It is the one Retry of its turn, and the connection begins in the next.
#[verifier::spinoff_prover]
proof fn lemma_once(h: Seq<Ev>, ls: Seq<Life>, p: SpecPlain)
    requires
        two_turns(h),
        ls.len() == 1 && ls[0] == retried_life(p),
    ensures
        retry_once(h, ls, 4),
{
    lemma_ticks(h);
    assert(born(ls[0]) == 7);
    reveal(retry_once);
}

/// The Retry's ID was given to no one else, and names no one.
#[verifier::spinoff_prover]
proof fn lemma_retry_caused(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, p: SpecPlain)
    requires
        two_turns(h),
        ls.len() == 1 && ls[0] == retried_life(p),
        retry_made(h, cfg, 4),
    ensures
        retry_ok(h, cfg, ls, 4),
        sent_for(h, cfg, ls, 4),
        retry_first(h, cfg, ls, 4),
{
    lemma_once(h, ls, p);
    assert forall|j: int, c: Seq<u8>| 0 <= j < ls.len() implies !#[trigger] names(h, cfg, ls[j], 4 - 1, c) by {
        lemma_unnamed(h, cfg, ls[j], p, c);
    }
    lemma_is_ok(h, cfg, ls, 4);
    lemma_cause(h, cfg, ls, 4);
    lemma_first_cause(h, cfg, ls, 4);
}

/// No reset went out and TLS drew nothing.
#[verifier::spinoff_prover]
proof fn lemma_apart(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, p: SpecPlain)
    requires
        ls.len() == 1 && ls[0] == retried_life(p),
    ensures
        resets_apart(h, cfg, ls),
        owned_once(ls),
        draws_apart(ls),
        forall|j: int, k: int| 0 <= j < k < ls.len() ==> ids_apart(h, cfg, #[trigger] ls[j], #[trigger] ls[k]),
        forall|j: int, m: int, n: int, x: Duty| 0 <= j < ls.len() ==> #[trigger] moves(h, cfg, ls, j, m, n, x),
{
    lemma_untold(ls[0], p);
    assert forall|j: int, m: int, n: int, x: Duty| 0 <= j < ls.len() implies #[trigger] moves(h, cfg, ls, j, m, n, x) by {
        if 0 <= m <= n < clocks(h).len() {
            assert(!in_debt(h, cfg, ls[j], clocks(h)[m], x));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_datagrams(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        two_turns(h),
        received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3) && received_ok(h, cfg, ls, 7) && answered_ok(h, cfg, ls, 7),
        sent_for(h, cfg, ls, 4) && retry_first(h, cfg, ls, 4),
    ensures
        sents_for(h, cfg, ls),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at) && answered_ok(h, cfg, ls, at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> retry_first(h, cfg, ls, at),
{
    lemma_which(h);
}

proof fn lemma_sealed_wired(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        crate::critic::get::whole::life_proved(h, cfg, l),
    ensures
        dgrams_wired(h, cfg, l),
{
}

/// `accounts_woven` of a history with one life, from each clause.
#[verifier::spinoff_prover]
proof fn lemma_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        begins_with(h, cfg),
        ls.len() == 1 && ls[0] == l,
        dgrams_wired(h, cfg, l),
        crate::critic::get::whole::life_proved(h, cfg, l),
        one_clock(h),
        resets_apart(h, cfg, ls),
        owned_once(ls),
        draws_apart(ls),
        sents_for(h, cfg, ls),
        forall|j: int, k: int| 0 <= j < k < ls.len() ==> ids_apart(h, cfg, #[trigger] ls[j], #[trigger] ls[k]),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> retry_first(h, cfg, ls, at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at),
    ensures
        accounts_woven(h, cfg, ls),
{
}

/// The clauses of `accounts_proved` beside `accounts_woven`, of one life. `accounts_woven` stays closed: opened, this ran out on one seed of five.
#[verifier::spinoff_prover]
proof fn lemma_beside(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        closes_known(h, cfg, l) && errors_end(h, cfg, l) && dgrams_sealed(h, cfg, l),
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
        goaways_ok(h, l),
        crate::rested::acts_rested(h, l),
        crate::client_reset::acts_reset(h, l),
        gone_known(h, cfg, l),
        crate::spent::dgrams_unspent(h, cfg, l),
        stays_home(h, l),
        closes_first(h, cfg, l),
        closes_timely(h, cfg, l),
        theirs_last(h, cfg, l),
        resets_last(l),
        accounts_woven(h, cfg, ls),
    ensures
        accounts_proved(h, cfg, ls),
{
    hide(accounts_woven);
    lemma_beside_ends(h, cfg, l, ls);
    lemma_beside_rest(h, cfg, l, ls);
}

/// Its clauses of the connection's end (split from `lemma_beside`, as the next is).
#[verifier::spinoff_prover]
proof fn lemma_beside_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        closes_known(h, cfg, l) && errors_end(h, cfg, l) && dgrams_sealed(h, cfg, l),
        gone_known(h, cfg, l),
        closes_first(h, cfg, l),
        closes_timely(h, cfg, l),
        theirs_last(h, cfg, l),
        resets_last(l),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> closes_known(h, cfg, #[trigger] ls[j]) && errors_end(h, cfg, ls[j]) && dgrams_sealed(h, cfg, ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> gone_known(h, cfg, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> closes_first(h, cfg, #[trigger] ls[j]) && closes_timely(h, cfg, ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> theirs_last(h, cfg, #[trigger] ls[j]) && resets_last(ls[j]),
{
}

#[verifier::spinoff_prover]
proof fn lemma_beside_rest(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
        goaways_ok(h, l),
        crate::rested::acts_rested(h, l),
        crate::client_reset::acts_reset(h, l),
        crate::spent::dgrams_unspent(h, cfg, l),
        stays_home(h, l),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> tokens_ok(h, cfg, #[trigger] ls[j]) && ids_drawn_for(h, ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> goaways_ok(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> crate::rested::acts_rested(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> crate::client_reset::acts_reset(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> crate::spent::dgrams_unspent(h, cfg, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> stays_home(h, #[trigger] ls[j]),
{
}

/// The proved clauses of a history with one life, from each.
#[verifier::spinoff_prover]
pub proof fn lemma_proved(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        begins_with(h, cfg),
        ls.len() == 1 && ls[0] == l,
        crate::critic::get::whole::life_proved(h, cfg, l),
        one_clock(h),
        resets_apart(h, cfg, ls),
        owned_once(ls),
        draws_apart(ls),
        sents_for(h, cfg, ls),
        forall|j: int, k: int| 0 <= j < k < ls.len() ==> ids_apart(h, cfg, #[trigger] ls[j], #[trigger] ls[k]),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> retry_first(h, cfg, ls, at),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at),
    ensures
        accounts_proved(h, cfg, ls),
{
    lemma_sealed_wired(h, cfg, l);
    lemma_woven(h, cfg, l, ls);
    lemma_beside(h, cfg, l, ls);
}

#[verifier::spinoff_prover]
proof fn lemma_together(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        accounts_proved(h, cfg, ls),
        recovery_proved(h, cfg, ls),
        life_ok(h, cfg, l),
        forall|j: int, m: int, n: int, x: Duty| 0 <= j < ls.len() ==> #[trigger] moves(h, cfg, ls, j, m, n, x),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at) && answered_ok(h, cfg, ls, at),
    ensures
        accounts(h, cfg, ls),
{
}

#[verifier::spinoff_prover]
proof fn lemma_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, p: SpecPlain)
    requires
        two_turns(h) && h[0] == (Ev::Start { cfg }),
        ls.len() == 1 && ls[0] == l && l == retried_life(p),
        life_ok(h, cfg, l),
        one_clock(h),
        received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3) && received_ok(h, cfg, ls, 7) && answered_ok(h, cfg, ls, 7),
        sent_for(h, cfg, ls, 4) && retry_first(h, cfg, ls, 4),
        woken_by(h, cfg, l),
    ensures
        accounts(h, cfg, ls),
{
    lemma_apart(h, cfg, ls, p);
    lemma_datagrams(h, cfg, ls);
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at) by {
        crate::critic::begun::lemma_received_begun(h, cfg, ls, at);
    }
    assert(gone_known(h, cfg, l) && gone_waited(h, cfg, l) && gone_kept(h, cfg, l) && gone_took(h, cfg, l));
    crate::critic::get::whole::lemma_recovery_is(h, cfg, l, ls);
    crate::critic::shut::lemma_one_datagram(l, 0);
    crate::critic::first::lemma_open_first(h, cfg, l, 0);
    crate::critic::get::whole::lemma_life_proved(h, cfg, l);
    lemma_proved(h, cfg, l, ls);
    lemma_together(h, cfg, l, ls);
}

/// The token of the second Initial.
pub proof fn lemma_token_back(h: Seq<Ev>, cfg: SpecConfig, at: int, read: u64, from: Addr, d: Seq<u8>)
    requires
        initial_of(d) is Some,
        initial_of(ev_data(h[at])) matches Some((_, _, tok)) && tok == retry_token(cfg.retry_key, ends_at(read), from.b@, first_id(d)),
        ev_peer(h[at]) == from && ev_now(h[at]) < ends_at(read),
    ensures
        token_in(h, cfg, at) == Token::Valid(first_id(d)),
{
    lemma_ids_short(d);
    lemma_token_good(cfg.retry_key, ends_at(read), from.b@, first_id(d), ev_now(h[at]));
}

/// The master's account accepts a server that asked a client to prove its address, and begins the connection when the client comes back.
/// The token is good: the address is the one it was sent to, and it has not expired.
#[verifier::spinoff_prover]
pub proof fn lemma_good_retried(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, read2: u64, pool2: Seq<u8>, d2: Seq<u8>,
    p: SpecPlain)
    requires
        pool.len() == crate::io::RAND_POOL,
        first_initial(d, pool),
        comes_back(cfg, read, pool, from, d, read2, d2, p),
    ensures
        ({
            let h = retried_run(cfg, read, pool, from, ok, d, read2, pool2, d2);
            &&& accounts(h, cfg, Seq::empty().push(retried_life(p)))
            &&& token_in(h, cfg, 7) == Token::Valid(first_id(d))
        }),
{
    let h = retried_run(cfg, read, pool, from, ok, d, read2, pool2, d2);
    let l = retried_life(p);
    let ls = Seq::<Life>::empty().push(l);
    lemma_events(cfg, read, pool, from, ok, d, read2, pool2, d2);
    lemma_timed(h, read, read2);
    lemma_retry_is_made(h, cfg, read, pool, from, d);
    lemma_retry_caused(h, cfg, ls, p);
    lemma_first_header(h, cfg, ls);
    lemma_not_there(h, ls, p);
    lemma_received_by_retry(h, cfg, ls, 3);
    assert(!stopped(h, 7)) by {
        lemma_which(h);
    }
    lemma_untold(l, p);
    lemma_birth_act(h, cfg, l, l.acts.take(0), 7, p, d2, d2.len());
    lemma_life_good(h, cfg, l, p);
    lemma_second_received(h, cfg, l, ls, p, d2);
    crate::critic::slept::lemma_no_wait(h, cfg, l);
    lemma_all(h, cfg, l, ls, p);
    lemma_token_back(h, cfg, 7, read, from, d);
}

#[verifier::spinoff_prover]
proof fn lemma_second_received(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, p: SpecPlain, d2: Seq<u8>)
    requires
        two_turns(h),
        ls.len() == 1 && ls[0] == l && l == retried_life(p),
        ev_data(h[7]) == d2 && d2.len() >= 1200 && initial_of(d2) is Some,
        p.kind is Initial,
        opens_to(d2, p.dcid, p, d2.len()),
    ensures
        received_ok(h, cfg, ls, 7) && answered_ok(h, cfg, ls, 7),
{
    lemma_untold(l, p);
    lemma_initial_is(d2);
    lemma_no_name(h, cfg, ls, 7);
    crate::critic::get::opens::lemma_first_whole(h, cfg, l, 7, d2, p, d2.len());
    assert(born(ls[0]) == 7);
    lemma_received_by_birth(h, cfg, ls, 7);
}

/// What such a connection tells its client: the ID the client chose first, which only the token still knows, and the ID the Retry gave
/// (RFC 9000 §7.3).
pub open spec fn retried_params(cfg: SpecConfig, o: Seq<u8>, c: Seq<u8>, scid: Seq<u8>) -> SpecTp {
    SpecTp {
        original_destination_connection_id: Some(o),
        retry_source_connection_id: Some(c),
        initial_source_connection_id: Some(scid),
        stateless_reset_token: Some(rfc_reset_token(cfg.reset_key, scid)),
        ..cfg.params@
    }
}

/// Those parameters are the ones the statement asks for, and the ones of a connection without a Retry are not.
pub proof fn lemma_retried_params(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Seq<u8>, scid: Seq<u8>)
    requires
        token_in(h, cfg, born(l)) == Token::Valid(o),
        server_tp_wf(retried_params(cfg, o, l.odcid, scid)),
        l.tp == spec_server_tp_bytes(retried_params(cfg, o, l.odcid, scid)),
    ensures
        tp_ok(h, cfg, l, scid),
{
    quic::tp::theorem_server_tp_roundtrip(retried_params(cfg, o, l.odcid, scid));
}

/// A connection after a Retry that names no Retry in its parameters: the client has to close it (RFC 9000 §7.3).
pub proof fn lemma_retry_untold_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, scid: Seq<u8>, t: SpecTp)
    requires
        token_in(h, cfg, born(l)) is Valid,
        rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(t),
        t.retry_source_connection_id is None,
    ensures
        !tp_ok(h, cfg, l, scid),
{
}

} // verus!
