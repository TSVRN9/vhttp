//! What the statement knows of the good run's connection after each act: TLS, keys, path, window, and that it is not ending.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::cc_init;
#[cfg(verus_keep_ghost)]
use quic::codes::PN_MAX;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;
#[cfg(verus_keep_ghost)]
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]
use tls::server::SpecServerHs;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// TLS after the first `n` acts.
pub open spec fn tls_at(r: Run, n: nat) -> (SpecServerHs, Seq<SpecTlsEvent>, Option<u64>) {
    if n <= 1 {
        (tls_new(), Seq::empty(), None)
    } else if n <= 5 {
        (r.s1, r.e1, None)
    } else {
        (r.s2, r.e1 + r.e2, None)
    }
}

/// What the two turns that hand TLS a message drew.
proof fn lemma_draws(r: Run)
    ensures
        hist(r)[2 + z(r)] == (Ev::Rand { bytes: crate::critic::hello::two_pools(r.pool1) }),
        hist(r)[6 + z(r)] == (Ev::Rand { bytes: crate::critic::hello::two_pools(r.pool2) }),
        hist(r).len() > 6 + z(r) && z(r) >= 0,
{
    lemma_event(r);
}

proof fn lemma_tls_rests(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>)
    requires
        b.len() > 0 && !(b.last() is Tls),
    ensures
        tls(h, cfg, l, b) == tls(h, cfg, l, b.drop_last()),
{
}

/// TLS takes one message with the turn's draw `pool`.
proof fn lemma_tls_takes(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, pool: Seq<u8>, s: SpecServerHs, ev: Seq<SpecTlsEvent>, s2: SpecServerHs,
    e: Seq<SpecTlsEvent>)
    requires
        b.len() > 0 && b.last() is Tls,
        tls(h, cfg, l, b.drop_last()) == (s, ev, None::<u64>),
        h[b.last()->Tls_rand] == (Ev::Rand { bytes: crate::critic::hello::two_pools(pool) }),
        pool.len() == crate::io::RAND_POOL,
        tls::server::spec_on_crypto(cfg.chains, l.tp, s, b.last()->Tls_level, b.last()->Tls_data, crate::io::rand_of(pool).tls) == (s2, Ok::<
            Seq<SpecTlsEvent>,
            u64,
        >(e)),
    ensures
        tls(h, cfg, l, b) == (s2, ev + e, None::<u64>),
{
    crate::critic::hello::lemma_two_pools(pool);
}

/// The first act that hands TLS a message ...
#[verifier::spinoff_prover]
proof fn lemma_tls_first(r: Run)
    requires
        within(r, 2),
        tls_good(r),
        tls(hist(r), r.cfg, life(r), upto(r, 1)) == tls_at(r, 1),
    ensures
        tls(hist(r), r.cfg, life(r), upto(r, 2)) == tls_at(r, 2),
{
    hide(tls);
    lemma_upto(r, 1);
    lemma_draws(r);
    reveal(tls_good);
    assert(Seq::<SpecTlsEvent>::empty() + r.e1 =~= r.e1);
    lemma_tls_takes(hist(r), r.cfg, life(r), upto(r, 2), r.pool1, tls_new(), Seq::empty(), r.s1, r.e1);
}

/// ... and the second.
#[verifier::spinoff_prover]
proof fn lemma_tls_second(r: Run)
    requires
        within(r, 6),
        tls_good(r),
        tls(hist(r), r.cfg, life(r), upto(r, 5)) == tls_at(r, 5),
    ensures
        tls(hist(r), r.cfg, life(r), upto(r, 6)) == tls_at(r, 6),
{
    hide(tls);
    lemma_upto(r, 5);
    lemma_draws(r);
    reveal(tls_good);
    lemma_tls_takes(hist(r), r.cfg, life(r), upto(r, 6), r.pool2, r.s1, r.e1, r.s2, r.e2);
}

proof fn lemma_tls_step(r: Run, m: nat)
    requires
        within(r, m + 1),
        tls_good(r),
        m == 1 || m == 5,
        tls(hist(r), r.cfg, life(r), upto(r, m)) == tls_at(r, m),
    ensures
        tls(hist(r), r.cfg, life(r), upto(r, m + 1)) == tls_at(r, m + 1),
{
    if m == 1 {
        lemma_tls_first(r);
    } else {
        lemma_tls_second(r);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_tls(r: Run, n: nat)
    requires
        within(r, n),
        tls_good(r),
    ensures
        tls(hist(r), r.cfg, life(r), upto(r, n)) == tls_at(r, n),
    decreases n,
{
    if n == 0 {
        assert(upto(r, 0) =~= Seq::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_tls(r, m);
        if m == 1 || m == 5 {
            lemma_tls_step(r, m);
        } else {
            lemma_each(m as int);
            lemma_tls_rests(hist(r), r.cfg, life(r), upto(r, n));
        }
    }
}

/// The handshake is complete from the sixth act on.
pub proof fn lemma_complete(r: Run, n: nat)
    requires
        within(r, n),
        tls_good(r),
        events_good(r),
    ensures
        hs_complete(hist(r), r.cfg, life(r), upto(r, n)) == (n >= 6),
        n >= 2 ==> their_tp(tls_at(r, n).1) == r.tp,
        n >= 2 ==> peer_params(tls_at(r, n).1) is Some,
{
    lemma_tls(r, n);
    reveal(events_good);
}

pub proof fn lemma_opened(r: Run, n: nat)
    requires
        within(r, n),
        r.p.kind is Initial,
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] upto(r, n)[i] == act(r, i),
        forall|i: int| 0 <= i < n && (#[trigger] upto(r, n)[i]) is Opened ==> i == 0 || i == 4 || i == 8 || i == 16,
        forall|i: int| 0 <= i < n && (#[trigger] upto(r, n)[i]) is Sent ==> i == 2 || i == 6 || i == 13,
        forall|i: int| 0 <= i < n && (#[trigger] upto(r, n)[i]) is Tick ==> i == 3 || i == 7 || i == 15,
        forall|i: int| 0 <= i < n ==> !((#[trigger] upto(r, n)[i]) is Refused) && !(upto(r, n)[i] is Reset) && ((upto(r, n)[i]) is Acked ==> i == 12) && !(upto(
            r,
            n,
        )[i] is Lost) && !(upto(r, n)[i] is Pto) && !(upto(r, n)[i] is Persist) && !(upto(r, n)[i] is Dropped) && !(upto(r, n)[i] is Gone),
{
    assert forall|i: int| 0 <= i < n implies #[trigger] upto(r, n)[i] == act(r, i) by {}
}

pub proof fn lemma_discarded(r: Run, n: nat)
    requires
        within(r, n),
        tls_good(r),
        events_good(r),
        r.p.kind is Initial,
    ensures
        discarded(hist(r), r.cfg, life(r), upto(r, n), PacketKind::Initial) == (n >= 5),
        discarded(hist(r), r.cfg, life(r), upto(r, n), PacketKind::Handshake) == (n >= 6),
        !discarded(hist(r), r.cfg, life(r), upto(r, n), PacketKind::OneRtt),
{
    lemma_complete(r, n);
    lemma_opened(r, n);
    if n >= 5 {
        assert(upto(r, n)[4] == act(r, 4));
    }
}

proof fn lemma_keys_hs(r: Run, n: nat)
    requires
        within(r, n),
        tls_good(r),
        events_good(r),
        2 <= n <= 5,
    ensures
        keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::Handshake, 0) == Some(r.hk),
{
    lemma_tls(r, n);
    reveal(events_good);
}

proof fn lemma_keys_early(r: Run, n: nat)
    requires
        within(r, n),
        tls_good(r),
        events_good(r),
    ensures
        keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::Initial, 0) == Some(rfc_initial_keys(r.p.dcid)),
        2 <= n <= 5 ==> keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::Handshake, 0) == Some(r.hk),
{
    if 2 <= n <= 5 {
        lemma_keys_hs(r, n);
    }
}

proof fn lemma_keys_late(r: Run, n: nat)
    requires
        6 <= n,
        within(r, n),
        tls_good(r),
        events_good(r),
    ensures
        keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::OneRtt, 0) == Some(r.ak),
        keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::OneRtt, 1) == Some(r.nk),
{
    lemma_tls(r, n);
    reveal(events_good);
    reveal_with_fuel(nth_secret, 2);
}

/// The keys each kind has.
pub proof fn lemma_keys(r: Run, n: nat)
    requires
        within(r, n),
        tls_good(r),
        events_good(r),
    ensures
        keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::Initial, 0) == Some(rfc_initial_keys(r.p.dcid)),
        2 <= n <= 5 ==> keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::Handshake, 0) == Some(r.hk),
        n >= 6 ==> keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::OneRtt, 0) == Some(r.ak),
        n >= 6 ==> keys_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::OneRtt, late_gen(r)) == Some(late_keys(r)),
{
    lemma_keys_early(r, n);
    if n >= 6 {
        lemma_keys_late(r, n);
    }
}

/// Where no path is forgotten, everything is since.
pub proof fn lemma_since(a: Seq<Act>, to: Addr)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Dropped),
    ensures
        since_drop(a, to) == a,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(!(a[a.len() - 1] is Dropped));
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !((#[trigger] a.drop_last()[i]) is Dropped) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_since(a.drop_last(), to);
        assert(a.drop_last().push(a.last()) =~= a);
    } else {
        assert(a =~= Seq::empty());
    }
}

/// The client is at one address, validated once its Handshake packet came.
pub proof fn lemma_validated(r: Run, n: nat)
    requires
        within(r, n),
        r.p.kind is Initial,
        r.p.frames.len() == 1,
        r.p.frames[0] is Crypto,
    ensures
        validated(hist(r), upto(r, n), r.from) == (n >= 5),
{
    lemma_opened(r, n);
    lemma_event(r);
    lemma_sent(r, n);
    lemma_got(r, n);
    lemma_since(upto(r, n), r.from);
    if n >= 5 {
        assert(upto(r, n)[4] == act(r, 4));
        assert(hist(r)[7 + z(r)] == event(r, 7 + z(r)));
    }
}

pub proof fn lemma_unchallenged(r: Run, n: nat)
    requires
        within(r, n),
    ensures
        forall|i: int, x: Addr, b: bool| 0 <= i < n ==> !#[trigger] challenged(hist(r), upto(r, n), i, x, b),
{
    assert forall|i: int, x: Addr, b: bool| 0 <= i < n implies !#[trigger] challenged(hist(r), upto(r, n), i, x, b) by {
        lemma_each(i);
        assert(upto(r, n)[i] == act(r, i));
        lemma_of_two(0, x, o_hello(r), o_flight(r));
        lemma_of_one(0, x, o_done(r));
        lemma_of_one(0, x, o_resp(r));
    }
}

/// No validation failed, so there is no path to leave.
pub proof fn lemma_none_stranded(r: Run, n: nat)
    requires
        within(r, n),
    ensures
        !left_stranded(hist(r), upto(r, n)),
{
    if n > 0 {
        lemma_each(n - 1);
    }
    crate::critic::lawful::lemma_not_stranded(hist(r), upto(r, n));
}

/// So no answer is waited for.
pub proof fn lemma_none_out(r: Run, n: nat)
    requires
        within(r, n),
    ensures
        forall|i: int, d: Seq<u8>, x: Addr| !#[trigger] out_at(hist(r), upto(r, n), i, d, x),
        forall|t: int| !#[trigger] lapse_by(hist(r), r.cfg, life(r), upto(r, n), t),
{
    lemma_unchallenged(r, n);
    assert forall|i: int, d: Seq<u8>, x: Addr| !#[trigger] out_at(hist(r), upto(r, n), i, d, x) by {
        if out_at(hist(r), upto(r, n), i, d, x) {
            crate::asked_from::lemma_asks_challenged(hist(r), upto(r, n), i, d, x);
        }
    }
}

pub proof fn lemma_path(r: Run, n: nat)
    requires
        1 <= n,
        within(r, n),
        r.p.kind is Initial,
    ensures
        current_path(hist(r), r.cfg, life(r), upto(r, n)) == r.from,
    decreases n,
{
    let m = (n - 1) as nat;
    lemma_upto(r, m);
    lemma_event(r);
    lemma_each(m as int);
    if n > 1 {
        lemma_path(r, m);
    }
}

/// Nothing was lost or probed, no new address confirmed, and the one packet acknowledged did not fill the window: it is the initial one.
pub proof fn lemma_window(r: Run, n: nat)
    requires
        within(r, n),
        r.p.kind is Initial,
        r.p.frames.len() == 1,
        r.p.frames[0] is Crypto,
    ensures
        cc(hist(r), upto(r, n), r.from).cwnd == cc_init(0).cwnd,
        probes(hist(r), upto(r, n)) == 0,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_window(r, m);
        lemma_each(m as int);
        lemma_validated(r, m);
        lemma_validated(r, n);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// Not ending
// ---------------------------------------------------------------------------------------------------------------------

/// The packet holds no close.
spec fn mute(p: SpecOutPacket) -> bool {
    forall|j: int| 0 <= j < p.frames.len() ==> !((#[trigger] p.frames[j]) is ConnectionClose)
}

proof fn lemma_mute(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        forall|i: int| 0 <= i < ps.len() ==> mute(#[trigger] ps[i]),
    ensures
        forall|i: int| 0 <= i < frames_of(now, to, ps).len() ==> !((#[trigger] frames_of(now, to, ps)[i]).f is ConnectionClose),
    decreases ps.len(),
{
    if ps.len() > 0 {
        assert forall|i: int| 0 <= i < ps.drop_last().len() implies mute(#[trigger] ps.drop_last()[i]) by {
            assert(ps.drop_last()[i] == ps[i]);
        }
        lemma_mute(now, to, ps.drop_last());
        assert(mute(ps[ps.len() - 1]));
    }
}

/// Of the run's packets none does.
proof fn lemma_all_mute(r: Run)
    ensures
        mute(o_hello(r)),
        mute(o_flight(r)),
        mute(o_done(r)),
        mute(o_resp(r)),
{
}

/// None of the datagrams it sends holds a close.
#[verifier::spinoff_prover]
proof fn lemma_sent_no_close(r: Run, n: nat)
    requires
        0 < n <= 16,
        within(r, n),
        upto(r, n).last() is Sent,
    ensures
        last_close(frames_of(0, arbitrary(), upto(r, n).last()->Sent_ps)) is None,
{
    hide(mute);
    hide(frames_of);
    hide(last_close);
    hide(o_hello);
    hide(o_flight);
    hide(o_done);
    hide(o_resp);
    let m = (n - 1) as nat;
    let ps = upto(r, n).last()->Sent_ps;
    lemma_upto(r, m);
    lemma_each(m as int);
    lemma_all_mute(r);
    assert(ps == two(o_hello(r), o_flight(r)) || ps == just(o_done(r)) || ps == just(o_resp(r)));
    lemma_mute(0, arbitrary(), ps);
    lemma_no_close(frames_of(0, arbitrary(), ps));
}

#[verifier::spinoff_prover]
pub proof fn lemma_still_open(r: Run, n: nat)
    requires
        n <= 16,
        within(r, n),
        r.p.frames.len() == 1,
        r.p.frames[0] is Crypto,
        r.p.kind is Initial,
    ensures
        closed_by_us(hist(r), upto(r, n)) is None,
        !closed_by_them(hist(r), upto(r, n)),
        !was_reset(upto(r, n)),
    decreases n,
{
    lemma_opened(r, n);
    lemma_got(r, n);
    lemma_no_close(got(r, n));
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_still_open(r, m);
        lemma_each(m as int);
        if upto(r, n).last() is Sent {
            lemma_sent_no_close(r, n);
        }
    }
}

pub proof fn lemma_no_close(fs: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is ConnectionClose),
    ensures
        last_close(fs) is None,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]).f is ConnectionClose) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_no_close(fs.drop_last());
    }
}

proof fn lemma_sealed_le(a: Seq<Act>, k: PacketKind, g: nat)
    ensures
        sealed(a, k, g) <= a.len(),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_sealed_le(a.drop_last(), k, g);
    }
}

proof fn lemma_count_le(xs: Seq<Pkt>, k: PacketKind)
    ensures
        count_of(xs, k) <= xs.len(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_count_le(xs.drop_last(), k);
    }
}

/// Far from any limit of a key or a packet number space.
pub proof fn lemma_unspent(r: Run, n: nat)
    requires
        within(r, n),
    ensures
        !spent(hist(r), r.cfg, life(r), upto(r, n)),
        forall|k: PacketKind, g: nat| #[trigger] sealed(upto(r, n), k, g) <= 17,
{
    let h = hist(r);
    let a = upto(r, n);
    lemma_packets(r, n);
    assert(pkts(h, a).len() <= 4);
    assert(pow2(31) > 1000) by {
        vstd::arithmetic::power2::lemma2_to64();
    }
    assert forall|k: PacketKind| #[trigger] sent_since_ack(h, a, k) <= 4 by {
        pkts(h, a).lemma_filter_len(|x: Pkt| x.k == k && forall|n: u64| #[trigger] is_acked(a, k, n) ==> n < x.pn);
    }
    assert forall|k: PacketKind, g: nat| #[trigger] sealed(a, k, g) <= 17 by {
        lemma_sealed_le(a, k, g);
    }
    lemma_count_le(pkts(h, a), PacketKind::OneRtt);
}

} // verus!
