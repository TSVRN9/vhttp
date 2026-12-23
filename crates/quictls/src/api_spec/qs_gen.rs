//! Key generations (RFC 9001 §6.1): the 1-RTT keys a connection holds are those of generation `g` of the secrets TLS gave, the
//! next ones of generation `g + 1`, the kept receive keys of generation `g - 1`, and the Key Phase bit is `g`'s parity. `g` is
//! what a run's log names a packet's keys by.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_held::*;
use super::qs_kp::*;
use crate::glue::*;
use crate::keys::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::p4d::*;
use tls::flight::Level;

verus! {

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

/// The 1-RTT keys of generation `g` from TLS's secrets, the client's `c` and the server's `s`: the header protection keys are
/// never updated (RFC 9001 §6).
pub open spec fn gen_keys(c: Seq<u8>, s: Seq<u8>, g: nat) -> SpecKeyPair {
    SpecKeyPair {
        rx: rfc_next_keys(nth_secret(c, g), rfc_packet_keys(c).hp),
        tx: rfc_next_keys(nth_secret(s, g), rfc_packet_keys(s).hp),
    }
}

/// `k` is at generation `g` of the secrets install `e` names, and `s` the secrets of the next.
pub open spec fn gen_of(e: TlsCall, k: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), g: nat) -> bool {
    let (c, t) = (e->client, e->server);
    &&& k.cur == gen_keys(c, t, g)
    &&& k.next == gen_keys(c, t, g + 1)
    &&& s == (nth_secret(c, g + 1), nth_secret(t, g + 1))
    &&& k.phase == (g % 2 == 1)
    &&& k.prev_rx matches Some(p) ==> g > 0 && p == gen_keys(c, t, (g - 1) as nat).rx
}

/// `k` is at generation `g` of the secrets the log's 1-RTT install names, and `s` the secrets of the next.
#[verifier::opaque]
pub open spec fn gen_at(log: Seq<TlsCall>, k: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), g: nat) -> bool {
    exists|i: int| #[trigger] installs(log, i, Level::OneRtt) && gen_of(log[i], k, s, g)
}

/// Whatever key phase there is, is at the generation it counts (`gen`).
pub open spec fn gen_ok(log: Seq<TlsCall>, kp: Option<SpecKeyPhase>, s: Option<(Seq<u8>, Seq<u8>)>) -> bool {
    kp matches Some(k) ==> s matches Some(x) && gen_at(log, k, x, k.gen)
}

/// The install is generation 0.
pub proof fn lemma_gen_install(log: Seq<TlsCall>, k: SpecKeyPair, s: (Seq<u8>, Seq<u8>))
    requires
        one_rtt_from(log, k, s),
    ensures
        gen_at(log, kp_at_install(k, s), s, 0),
{
    reveal(one_rtt_from);
    reveal(gen_at);
    reveal(sec_next);
    reveal(keys_of_sec);
    let i = choose|i: int| #[trigger] installs(log, i, Level::OneRtt) && k == entry_keys(log[i])
        && s == sec_next((log[i]->client, log[i]->server));
    let (c, t) = (log[i]->client, log[i]->server);
    reveal_with_fuel(nth_secret, 2);
    assert(k == gen_keys(c, t, 0));
    assert(keys_of_sec(s, k) == gen_keys(c, t, 1));
    assert(gen_of(log[i], kp_at_install(k, s), s, 0));
}

/// Later entries change nothing.
pub proof fn lemma_gen_ext(a: Seq<TlsCall>, b: Seq<TlsCall>, kp: Option<SpecKeyPhase>, s: Option<(Seq<u8>, Seq<u8>)>)
    requires
        log_ext(a, b),
        gen_ok(a, kp, s),
    ensures
        gen_ok(b, kp, s),
{
    if let Some(k) = kp {
        lemma_gen_ext_at(a, b, k, s->Some_0, k.gen);
    }
}

pub proof fn lemma_gen_ext_at(a: Seq<TlsCall>, b: Seq<TlsCall>, k: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), g: nat)
    requires
        log_ext(a, b),
        gen_at(a, k, s, g),
    ensures
        gen_at(b, k, s, g),
{
    reveal(log_ext);
    reveal(gen_at);
    let i = choose|i: int| #[trigger] installs(a, i, Level::OneRtt) && gen_of(a[i], k, s, g);
    assert(b[i] == a[i]);
    assert(installs(b, i, Level::OneRtt));
}

/// `b` is `a`, or one rotation on: the keys and the secrets one phase on.
pub open spec fn kp_shifted(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, nn: SpecKeyPair) -> bool {
    match a {
        None => b is None,
        Some(a) => b matches Some(b) && {
            ||| b.phase == a.phase && b.gen == a.gen && b.tx == a.tx && b.cur == a.cur && b.next == a.next && (b.prev_rx is None || b.prev_rx == a.prev_rx)
            ||| b.phase != a.phase && b.gen == a.gen + 1 && b.tx == a.tx && b.cur == a.next && b.next == nn && b.prev_rx == Some(
                a.cur.rx,
            )
        },
    }
}

proof fn lemma_nth_next(s: Seq<u8>, g: nat)
    ensures
        nth_secret(s, g + 1) == rfc_next_secret(nth_secret(s, g)),
{
    hide(rfc_next_secret);
}

/// `gen_of` one key update on.
proof fn lemma_gen_next(e: TlsCall, a: SpecKeyPhase, b: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), g: nat)
    requires
        gen_of(e, a, s, g),
        b.phase != a.phase,
        b.cur == a.next,
        b.next == keys_of_sec(sec_next(s), a.cur),
        b.prev_rx == Some(a.cur.rx) || b.prev_rx is None,
    ensures
        gen_of(e, b, sec_next(s), g + 1),
{
    hide(nth_secret);
    hide(rfc_packet_keys);
    let (c, t) = (e->client, e->server);
    lemma_nth_next(c, g + 1);
    lemma_nth_next(t, g + 1);
    reveal(sec_next);
    reveal(keys_of_sec);
}

/// A key update is one generation on, and anything else none.
pub proof fn lemma_gen_shift(log: Seq<TlsCall>, a: SpecKeyPhase, b: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), g: nat)
    requires
        gen_at(log, a, s, g),
        kp_shifted(Some(a), Some(b), keys_of_sec(sec_next(s), a.cur)),
    ensures
        b.phase == a.phase ==> gen_at(log, b, s, g),
        b.phase != a.phase ==> gen_at(log, b, sec_next(s), g + 1),
{
    hide(gen_keys);
    hide(nth_secret);
    reveal(gen_at);
    let i = choose|i: int| #[trigger] installs(log, i, Level::OneRtt) && gen_of(log[i], a, s, g);
    if b.phase != a.phase {
        lemma_gen_next(log[i], a, b, s, g);
    } else {
        assert(gen_of(log[i], b, s, g));
    }
}

/// `gen_ok` once packets were sealed or the old receive keys went: the keys in use stay.
pub proof fn lemma_gen_sent(log: Seq<TlsCall>, a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, s: Option<(Seq<u8>, Seq<u8>)>)
    requires
        gen_ok(log, a, s),
        b matches Some(k) ==> a matches Some(j) && k.gen == j.gen && k.phase == j.phase && k.cur == j.cur && k.next == j.next && (
        k.prev_rx is None || k.prev_rx == j.prev_rx),
    ensures
        gen_ok(log, b, s),
{
    hide(gen_keys);
    hide(nth_secret);
    if let Some(k) = b {
        reveal(gen_at);
        let i = choose|i: int| #[trigger] installs(log, i, Level::OneRtt) && gen_of(log[i], a->Some_0, s->Some_0, k.gen);
        assert(gen_of(log[i], k, s->Some_0, k.gen));
    }
}

/// `gen_ok` over a step of the key phase.
pub proof fn lemma_gen_moved(log: Seq<TlsCall>, a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, s: Option<(Seq<u8>, Seq<u8>)>)
    requires
        gen_ok(log, a, s),
        a matches Some(k) ==> kp_shifted(a, b, keys_of_sec(sec_next(s->Some_0), k.cur)),
        a is None ==> b is None,
    ensures
        gen_ok(log, b, sec_after(a, b, s)),
{
    hide(gen_at);
    if a is Some {
        lemma_gen_shift(log, a->Some_0, b->Some_0, s->Some_0, a->Some_0.gen);
    }
}

} // verus!
