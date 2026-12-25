//! `acts_heard` from `told_by`: a fold over a life's acts is the fold over its connection's log (`norm`), so each clause that
//! `acts_ok` proves of an entry holds of the act.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::fed::*;
use crate::heard::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::theorem::*;
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::kp_bit;
use quic::codes::KEY_UPDATE_ERROR;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
use quictls::api_spec::qs_acts::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gen::gen_keys;
use quictls::api_spec::qs_held::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_taken::{began, began_at, gen_by, gens_by};
use quictls::api_spec::qs_tls::*;
use quictls::glue::TlsCall;
use tls::config::SpecCertChain;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::*;

verus! {

// ---- what `norm` keeps -------------------------------------------------------------------------------------------------

pub proof fn lemma_norm_len(x: Seq<TlsCall>)
    ensures
        norm(x).len() == count(x),
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_norm_len(x.drop_last());
    }
}

/// The kept entries of a prefix are a prefix of the kept ones.
pub proof fn lemma_norm_take(x: Seq<TlsCall>, n: int)
    requires
        0 <= n <= x.len(),
    ensures
        count(x.take(n)) <= count(x),
        norm(x.take(n)) == norm(x).take(count(x.take(n)) as int),
    decreases x.len(),
{
    lemma_norm_len(x);
    lemma_norm_len(x.take(n));
    if n == x.len() {
        assert(x.take(n) =~= x);
        assert(norm(x).take(count(x) as int) =~= norm(x));
    } else {
        let a = x.drop_last();
        assert(x.take(n) =~= a.take(n));
        lemma_norm_take(a, n);
        lemma_norm_len(a);
        assert(norm(x).take(count(x.take(n)) as int) =~= norm(a).take(count(x.take(n)) as int));
    }
}

/// One more entry.
pub proof fn lemma_norm_push(x: Seq<TlsCall>, e: TlsCall)
    ensures
        kept(e) ==> norm(x.push(e)) == norm(x).push(plain(e, seen_in(x, e))) && count(x.push(e)) == count(x) + 1,
        !kept(e) ==> norm(x.push(e)) == norm(x) && count(x.push(e)) == count(x),
{
    assert(x.push(e).drop_last() =~= x);
}

/// The entry at `i`, if it is kept.
pub proof fn lemma_norm_here(x: Seq<TlsCall>, i: int)
    requires
        0 <= i < x.len(),
        kept(x[i]),
    ensures
        count(x.take(i)) < count(x),
        norm(x)[count(x.take(i)) as int] == plain(x[i], seen_in(x.take(i), x[i])),
{
    assert(x.take(i + 1) =~= x.take(i).push(x[i]));
    lemma_norm_push(x.take(i), x[i]);
    lemma_norm_take(x, i + 1);
    lemma_norm_len(x.take(i));
    lemma_norm_len(x);
    let n = norm(x.take(i + 1));
    assert(n[count(x.take(i)) as int] == norm(x)[count(x.take(i)) as int]);
}

/// Where kept entry `n` is.
proof fn lemma_norm_at(x: Seq<TlsCall>, n: nat) -> (m: int)
    requires
        n < count(x),
    ensures
        0 <= m < x.len(),
        kept(x[m]),
        count(x.take(m)) == n,
    decreases x.len(),
{
    let a = x.drop_last();
    if n < count(a) {
        let m = lemma_norm_at(a, n);
        assert(x.take(m) =~= a.take(m));
        m
    } else {
        assert(x.take(x.len() - 1) =~= a);
        x.len() - 1
    }
}

/// The entry of `y` that entry `i` of `x` is, when both keep the same.
pub proof fn lemma_twin(x: Seq<TlsCall>, y: Seq<TlsCall>, i: int) -> (m: int)
    requires
        norm(x) == norm(y),
        0 <= i < x.len(),
        kept(x[i]),
    ensures
        0 <= m < y.len(),
        kept(y[m]),
        norm(x.take(i)) == norm(y.take(m)),
        count(x.take(i)) == count(y.take(m)),
        plain(x[i], seen_in(x.take(i), x[i])) == plain(y[m], seen_in(y.take(m), y[m])),
{
    lemma_norm_here(x, i);
    lemma_norm_len(x);
    lemma_norm_len(y);
    let m = lemma_norm_at(y, count(x.take(i)));
    lemma_norm_here(y, m);
    lemma_norm_take(x, i);
    lemma_norm_take(y, m);
    m
}

/// Prefixes that keep as many keep the same.
proof fn lemma_same_seen(x: Seq<TlsCall>, y: Seq<TlsCall>, s: int, t: int)
    requires
        norm(x) == norm(y),
        0 <= s <= x.len(),
        0 <= t <= y.len(),
        count(x.take(s)) == count(y.take(t)),
    ensures
        norm(x.take(s)) == norm(y.take(t)),
{
    lemma_norm_take(x, s);
    lemma_norm_take(y, t);
}

/// Entries that are not kept change nothing.
pub proof fn lemma_norm_idle(x: Seq<TlsCall>, y: Seq<TlsCall>)
    requires
        x.is_prefix_of(y),
        forall|i: int| x.len() <= i < y.len() ==> !kept(#[trigger] y[i]),
    ensures
        norm(y) == norm(x),
    decreases y.len(),
{
    if y.len() == x.len() {
        assert(x =~= y);
    } else {
        let b = y.drop_last();
        assert(x =~= b.take(x.len() as int));
        assert forall|i: int| x.len() <= i < b.len() implies !kept(#[trigger] b[i]) by {
            assert(b[i] == y[i]);
        }
        lemma_norm_idle(x, b);
        assert(y.last() == y[y.len() - 1]);
    }
}

// ---- the folds over a log ----------------------------------------------------------------------------------------------

proof fn lemma_fold_push(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>, e: TlsCall)
    ensures
        tls_fold(cfg, tp, x.push(e)) == ({
            let (s, evs, stop) = tls_fold(cfg, tp, x);
            match e {
                TlsCall::Fed { level, data, rand, .. } if stop is None => match spec_on_crypto(cfg, tp, s, level, data, rand) {
                    (n, Ok(o)) => (n, evs + o, None),
                    (n, Err(c)) => (n, evs, Some(c)),
                },
                _ => (s, evs, stop),
            }
        }),
{
    hide(spec_on_crypto);
    assert(x.push(e).drop_last() =~= x);
}

proof fn lemma_fold_norm(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>)
    ensures
        tls_fold(cfg, tp, norm(x)) == tls_fold(cfg, tp, x),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        assert(a.push(e) =~= x);
        lemma_fold_norm(cfg, tp, a);
        lemma_norm_push(a, e);
        lemma_fold_push(cfg, tp, a, e);
        lemma_fold_push(cfg, tp, norm(a), plain(e, seen_in(a, e)));
    }
}

/// Two logs that keep the same are one run of TLS.
pub proof fn lemma_fold_same(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>, y: Seq<TlsCall>)
    requires
        norm(x) == norm(y),
    ensures
        tls_fold(cfg, tp, x) == tls_fold(cfg, tp, y),
{
    lemma_fold_norm(cfg, tp, x);
    lemma_fold_norm(cfg, tp, y);
}

proof fn lemma_got_norm(x: Seq<TlsCall>, k: PacketKind)
    ensures
        largest_got(norm(x), k) == largest_got(x, k),
        forall|pn: u64| #[trigger] was_got(norm(x), k, pn) == was_got(x, k, pn),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        assert(a.push(e) =~= x);
        lemma_got_norm(a, k);
        lemma_norm_push(a, e);
        lemma_got_push(a, e);
        let f = plain(e, seen_in(a, e));
        lemma_got_push(norm(a), f);
        assert(norm(a).push(f).drop_last() =~= norm(a));
        assert forall|pn: u64| #[trigger] was_got(norm(x), k, pn) == was_got(x, k, pn) by {
            assert(was_got(a.push(e), k, pn) == (was_got(a, k, pn) || got_is(e, k, pn)));
            assert(was_got(norm(a), k, pn) == was_got(a, k, pn));
            assert(got_is(f, k, pn) == got_is(e, k, pn));
            if kept(e) {
                assert(was_got(norm(a).push(f), k, pn) == (was_got(norm(a), k, pn) || got_is(f, k, pn)));
            }
        }
    } else {
        assert(norm(x) =~= x);
    }
}

pub proof fn lemma_got_same(x: Seq<TlsCall>, y: Seq<TlsCall>, k: PacketKind)
    requires
        norm(x) == norm(y),
    ensures
        largest_got(x, k) == largest_got(y, k),
        forall|pn: u64| #[trigger] was_got(x, k, pn) == was_got(y, k, pn),
{
    lemma_got_norm(x, k);
    lemma_got_norm(y, k);
    assert forall|pn: u64| #[trigger] was_got(x, k, pn) == was_got(y, k, pn) by {
        assert(was_got(norm(x), k, pn) == was_got(x, k, pn));
        assert(was_got(norm(y), k, pn) == was_got(y, k, pn));
    }
}

/// What TLS gave stays given.
proof fn lemma_fold_more(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>, n: int, e: SpecTlsEvent)
    requires
        0 <= n <= x.len(),
        tls_fold(cfg, tp, x.take(n)).1.contains(e),
    ensures
        tls_fold(cfg, tp, x).1.contains(e),
    decreases x.len(),
{
    hide(spec_on_crypto);
    if n == x.len() {
        assert(x.take(n) =~= x);
    } else {
        let a = x.drop_last();
        assert(x.take(n) =~= a.take(n));
        lemma_fold_more(cfg, tp, a, n, e);
        assert(a.push(x.last()) =~= x);
        lemma_fold_push(cfg, tp, a, x.last());
        let (u, v) = (tls_fold(cfg, tp, a).1, tls_fold(cfg, tp, x).1);
        let i = choose|i: int| 0 <= i < u.len() && u[i] == e;
        assert(v[i] == e);
    }
}

/// No secrets, or TLS has left the ClientHello and each level's came once.
spec fn once(s: SpecServerHs, evs: Seq<SpecTlsEvent>) -> bool {
    &&& forall|i: int| 0 <= i < evs.len() && #[trigger] spec_secrets_of(evs[i]) is Some ==> spec_rank(s.phase) <= 1
    &&& forall|i: int, j: int|
        0 <= i < evs.len() && 0 <= j < evs.len() && #[trigger] spec_secrets_of(evs[i]) is Some && spec_secrets_of(evs[i])
            == #[trigger] spec_secrets_of(evs[j]) ==> i == j
}

#[verifier::spinoff_prover]
proof fn lemma_once_step(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, evs: Seq<SpecTlsEvent>, level: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        once(s, evs),
    ensures
        ({
            let (n, r) = spec_on_crypto(cfg, tp, s, level, data, rand);
            match r {
                Ok(o) => once(n, evs + o),
                Err(_) => once(n, evs),
            }
        }),
{
    hide(spec_on_crypto);
    theorem_event_discipline(cfg, tp, s, level, data, rand);
    theorem_secrets_once(cfg, tp, s, level, data, rand);
    theorem_new_data_level(cfg, tp, s, level, data, rand);
    let (n, r) = spec_on_crypto(cfg, tp, s, level, data, rand);
    if let Ok(o) = r {
        let v = evs + o;
        assert forall|i: int| 0 <= i < v.len() implies #[trigger] v[i] == if i < evs.len() { evs[i] } else { o[i - evs.len()] } by {}
        assert forall|i: int| 0 <= i < v.len() && #[trigger] spec_secrets_of(v[i]) is Some implies spec_rank(n.phase) <= 1 by {
            if i < evs.len() {
                assert(spec_secrets_of(evs[i]) is Some);
            } else {
                assert(spec_secrets_of(o[i - evs.len()]) is Some);
            }
        }
        assert forall|i: int, j: int|
            0 <= i < v.len() && 0 <= j < v.len() && #[trigger] spec_secrets_of(v[i]) is Some && spec_secrets_of(v[i])
                == #[trigger] spec_secrets_of(v[j]) implies i == j by {
            let m = evs.len() as int;
            if i < m && j < m {
                assert(spec_secrets_of(evs[i]) == spec_secrets_of(evs[j]));
            } else if i >= m && j >= m {
                let lv = spec_secrets_of(v[i])->0;
                assert(spec_secrets_level(o[i - m], lv) && spec_secrets_level(o[j - m], lv));
            } else {
                let (a, b) = if i < m { (i, j - m) } else { (j, i - m) };
                assert(spec_secrets_of(evs[a]) is Some);
                assert(o[b] is Secrets);
            }
        }
    }
}

proof fn lemma_once(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<TlsCall>)
    ensures
        once(tls_fold(cfg, tp, x).0, tls_fold(cfg, tp, x).1),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        lemma_once(cfg, tp, a);
        assert(a.push(e) =~= x);
        lemma_fold_push(cfg, tp, a, e);
        let (s, evs, stop) = tls_fold(cfg, tp, a);
        if let TlsCall::Fed { level, data, rand, .. } = e {
            lemma_once_step(cfg, tp, s, evs, level, data, rand);
        }
    }
}

/// The one `Secrets` event of level `l` is the one `secrets` finds.
proof fn lemma_secrets_found(evs: Seq<SpecTlsEvent>, i: int, l: Level, c: Seq<u8>, s: Seq<u8>)
    requires
        0 <= i < evs.len(),
        evs[i] == (SpecTlsEvent::Secrets { level: l, client: c, server: s }),
        forall|j: int| 0 <= j < evs.len() && #[trigger] spec_secrets_of(evs[j]) == Some(l) ==> j == i,
    ensures
        secrets(evs, l) == Some((c, s)),
    decreases evs.len(),
{
    if i < evs.len() - 1 {
        let a = evs.drop_last();
        assert(spec_secrets_of(evs[evs.len() - 1]) != Some(l));
        assert forall|j: int| 0 <= j < a.len() && #[trigger] spec_secrets_of(a[j]) == Some(l) implies j == i by {
            assert(spec_secrets_of(evs[j]) == Some(l));
        }
        lemma_secrets_found(a, i, l, c, s);
    }
}

/// The secrets an entry installed are TLS's for that level.
proof fn lemma_installed_secrets(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, m: int, i: int, l: Level)
    requires
        acts_ok(cfg, tp, log),
        0 <= m <= log.len(),
        installs(log.take(m), i, l),
    ensures
        secrets(tls_fold(cfg, tp, log.take(m)).1, l) == Some((log[i]->client, log[i]->server)),
{
    let y = log.take(m);
    let (c, s) = (log[i]->client, log[i]->server);
    let e = SpecTlsEvent::Secrets { level: l, client: c, server: s };
    assert(y[i] == log[i]);
    assert(tls_fold(cfg, tp, y.take(i)).1.contains(e)) by {
        reveal(acts_ok);
        assert(may_follow(cfg, tp, log.take(i), log[i]));
        reveal(gave);
        assert(y.take(i) =~= log.take(i));
    }
    lemma_fold_more(cfg, tp, y, i, e);
    lemma_once(cfg, tp, y);
    let evs = tls_fold(cfg, tp, y).1;
    let k = choose|k: int| 0 <= k < evs.len() && evs[k] == e;
    assert(spec_secrets_of(evs[k]) == Some(l));
    lemma_secrets_found(evs, k, l, c, s);
}

// ---- the folds over a life's acts ----------------------------------------------------------------------------------------

pub proof fn lemma_raw_take(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        raw(h, a.take(n)) == raw(h, a).take(n),
{
    assert(raw(h, a.take(n)) =~= raw(h, a).take(n));
}

pub proof fn lemma_tls_raw(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, raw(h, a)),
    decreases a.len(),
{
    hide(spec_on_crypto);
    if a.len() == 0 {
        assert(tls_new() == tls::whole::hs_start()) by {
            assert(Seq::<u8>::empty() =~= seq![]);
        }
    } else {
        let b = a.drop_last();
        lemma_tls_raw(h, cfg, l, b);
        assert(raw(h, a).drop_last() =~= raw(h, b));
        assert(raw(h, a).last() == raw1(h, a.last()));
    }
}

proof fn lemma_largest_raw(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    ensures
        largest_opened(a, k) == largest_got(raw(h, a), k),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_largest_raw(h, b, k);
        assert(raw(h, a).drop_last() =~= raw(h, b));
        assert(raw(h, a).last() == raw1(h, a.last()));
    }
}

pub proof fn lemma_opened_raw(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64)
    ensures
        was_opened(a, k, pn) == was_got(raw(h, a), k, pn),
{
    reveal(was_got);
    let x = raw(h, a);
    assert forall|i: int| 0 <= i < a.len() implies x[i] == raw1(h, #[trigger] a[i]) by {}
    if was_opened(a, k, pn) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == pn);
        assert(got_is(x[i], k, pn));
    }
    if was_got(x, k, pn) {
        let i = choose|i: int| 0 <= i < x.len() && got_is(#[trigger] x[i], k, pn);
        assert(a[i] is Opened);
    }
}

// ---- the clauses of `taken_ok` -------------------------------------------------------------------------------------------

proof fn lemma_nth_off(d: Seq<u8>, n: nat)
    ensures
        nth_off(d, n) == quic::api_spec::opened::nth_off(d, n),
    decreases n,
{
    if n > 0 {
        lemma_nth_off(d, (n - 1) as nat);
    }
}

proof fn lemma_packet_at(d: Seq<u8>, off: nat)
    requires
        quic::api_spec::opened::packet_at(d, off),
    ensures
        packet_at(d, off),
{
    let n = choose|n: nat| #[trigger] quic::api_spec::opened::nth_off(d, n) == off;
    lemma_nth_off(d, n);
    assert(nth_off(d, n) == off);
}

proof fn lemma_nth_secret(s: Seq<u8>, g: nat)
    ensures
        nth_secret(s, g) == quictls::api_spec::qs_gen::nth_secret(s, g),
    decreases g,
{
    if g > 0 {
        lemma_nth_secret(s, (g - 1) as nat);
    }
}

/// The key the log says is the life's.
#[verifier::spinoff_prover]
pub proof fn lemma_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, m: int, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        acts_ok(cfg.chains, l.tp, log),
        l.odcid == odcid_of(log),
        0 < m <= log.len(),
        norm(raw(h, a)) == norm(log.take(m)),
        key_is(log.take(m), k, g, key),
    ensures
        keys_of(h, cfg, l, a, k, g) == Some(key),
{
    let y = log.take(m);
    assert(tls(h, cfg, l, a).1 == tls_fold(cfg.chains, l.tp, y).1) by {
        lemma_tls_raw(h, cfg, l, a);
        lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    }
    lemma_keys_at(h, cfg, l, a, log, m, k, g, key);
}

#[verifier::spinoff_prover]
proof fn lemma_keys_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, m: int, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        acts_ok(cfg.chains, l.tp, log),
        l.odcid == odcid_of(log),
        0 < m <= log.len(),
        tls(h, cfg, l, a).1 == tls_fold(cfg.chains, l.tp, log.take(m)).1,
        key_is(log.take(m), k, g, key),
    ensures
        keys_of(h, cfg, l, a, k, g) == Some(key),
{
    match k {
        PacketKind::Initial => lemma_keys_at_initial(h, cfg, l, a, log, m, g, key),
        PacketKind::Handshake => lemma_keys_at_hs(h, cfg, l, a, log, m, g, key),
        PacketKind::OneRtt => lemma_keys_at_app(h, cfg, l, a, log, m, g, key),
    }
}

#[verifier::spinoff_prover]
proof fn lemma_keys_at_initial(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, m: int, g: nat, key: SpecKeyPair)
    requires
        l.odcid == odcid_of(log),
        0 < m <= log.len(),
        key_is(log.take(m), PacketKind::Initial, g, key),
    ensures
        keys_of(h, cfg, l, a, PacketKind::Initial, g) == Some(key),
{
    assert(log.take(m)[0] == log[0]);
}

#[verifier::spinoff_prover]
proof fn lemma_keys_at_hs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, m: int, g: nat, key: SpecKeyPair)
    requires
        acts_ok(cfg.chains, l.tp, log),
        l.odcid == odcid_of(log),
        0 < m <= log.len(),
        tls(h, cfg, l, a).1 == tls_fold(cfg.chains, l.tp, log.take(m)).1,
        key_is(log.take(m), PacketKind::Handshake, g, key),
    ensures
        keys_of(h, cfg, l, a, PacketKind::Handshake, g) == Some(key),
{
    let y = log.take(m);
    let i = choose|i: int| #[trigger] installs(y, i, Level::Handshake) && key == entry_keys(y[i]);
    lemma_installed_secrets(cfg.chains, l.tp, log, m, i, Level::Handshake);
    assert(y[i] == log[i]);
    lemma_keys_hs(h, cfg, l, a, log[i]);
}

#[verifier::spinoff_prover]
proof fn lemma_keys_at_app(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, m: int, g: nat, key: SpecKeyPair)
    requires
        acts_ok(cfg.chains, l.tp, log),
        l.odcid == odcid_of(log),
        0 < m <= log.len(),
        tls(h, cfg, l, a).1 == tls_fold(cfg.chains, l.tp, log.take(m)).1,
        key_is(log.take(m), PacketKind::OneRtt, g, key),
    ensures
        keys_of(h, cfg, l, a, PacketKind::OneRtt, g) == Some(key),
{
    let y = log.take(m);
    let i = choose|i: int| #[trigger] installs(y, i, Level::OneRtt) && key == gen_keys(y[i]->client, y[i]->server, g);
    lemma_installed_secrets(cfg.chains, l.tp, log, m, i, Level::OneRtt);
    assert(y[i] == log[i]);
    lemma_keys_app(h, cfg, l, a, g, log[i]->client, log[i]->server);
}

proof fn lemma_keys_hs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: TlsCall)
    requires
        secrets(tls(h, cfg, l, a).1, Level::Handshake) == Some((e->client, e->server)),
    ensures
        keys_of(h, cfg, l, a, PacketKind::Handshake, 0) == Some(entry_keys(e)),
{
}

#[verifier::spinoff_prover]
proof fn lemma_keys_app(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, g: nat, c: Seq<u8>, s: Seq<u8>)
    requires
        secrets(tls(h, cfg, l, a).1, Level::OneRtt) == Some((c, s)),
    ensures
        keys_of(h, cfg, l, a, PacketKind::OneRtt, g) == Some(gen_keys(c, s, g)),
{
    hide(quictls::keys::rfc_next_keys);
    hide(quictls::keys::rfc_packet_keys);
    hide(quictls::api_spec::qs_gen::nth_secret);
    hide(nth_secret);
    lemma_nth_secret(c, g);
    lemma_nth_secret(s, g);
}

/// Two logs that keep the same have their Handshake packets at one place: `x`'s are of its last datagram if `y`'s are.
#[verifier::spinoff_prover]
proof fn lemma_hs_same(x: Seq<TlsCall>, y: Seq<TlsCall>, i: int, j: int)
    requires
        norm(x) == norm(y),
        quictls::api_spec::qs_acts::hs_last(y),
        0 <= i < j < x.len(),
        is_hs(x[i]),
        seen_by(x[j], j as nat),
        x[j] is Got || x[j] is Bad,
        kept(x[j]),
        forall|t: int| 0 <= t < y.len() ==> seen_by(#[trigger] y[t], t as nat),
    ensures
        seen_by(x[j], i as nat),
{
    let (m, n) = (lemma_twin(x, y, i), lemma_twin(x, y, j));
    lemma_count_kept(x, i, j);
    lemma_count_less(y, m, n);
    assert(is_hs(y[m]));
    assert(seen_by(y[n], m as nat)) by {
        reveal(quictls::api_spec::qs_acts::hs_last);
    }
    assert(seen_by(y[n], n as nat));
    let s = seen_of(x[j]);
    let t = seen_of(y[n]);
    assert(x.take(j).take(s as int) =~= x.take(s as int));
    assert(y.take(n).take(t as int) =~= y.take(t as int));
    lemma_count_mono(y, t as int, m);
    if s > i {
        lemma_count_kept(x, i, s as int);
    }
}

spec fn seen_of(e: TlsCall) -> nat {
    match e {
        TlsCall::Got { seen, .. } | TlsCall::Bad { seen, .. } => seen,
        _ => 0,
    }
}

proof fn lemma_count_mono(x: Seq<TlsCall>, i: int, j: int)
    requires
        0 <= i <= j <= x.len(),
    ensures
        count(x.take(i)) <= count(x.take(j)),
{
    assert(x.take(i) =~= x.take(j).take(i));
    lemma_norm_take(x.take(j), i);
}

/// A kept entry counts.
proof fn lemma_count_kept(x: Seq<TlsCall>, i: int, j: int)
    requires
        0 <= i < j <= x.len(),
        kept(x[i]),
    ensures
        count(x.take(i)) < count(x.take(j)),
{
    assert(x.take(i + 1) =~= x.take(i).push(x[i]));
    lemma_norm_push(x.take(i), x[i]);
    lemma_count_mono(x, i + 1, j);
}

proof fn lemma_count_less(y: Seq<TlsCall>, m: int, n: int)
    requires
        0 <= m < y.len(),
        0 <= n < y.len(),
        count(y.take(m)) < count(y.take(n)),
    ensures
        m < n,
{
    if n <= m {
        lemma_count_mono(y, n, m);
    }
}

/// `hs_last` of the acts, from that of the log.
#[verifier::spinoff_prover]
pub proof fn lemma_hs_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, y),
        quictls::api_spec::qs_acts::hs_last(y),
    ensures
        crate::master::handshake::hs_last(a),
{
    reveal(told_by);
    let x = raw(h, a);
    assert forall|t: int| 0 <= t < y.len() implies seen_by(#[trigger] y[t], t as nat) by {
        lemma_entry_seen(cfg.chains, l.tp, y, t);
    }
    assert forall|i: int, j: int| #![trigger a[i], a[j]] 0 <= i < j < a.len() && (a[i] matches Act::Opened { p, .. } && p.kind is Handshake) implies {
        &&& a[j] matches Act::Opened { seen, .. } ==> seen <= i
        &&& a[j] matches Act::Refused { seen, .. } ==> seen <= i
    } by {
        if a[j] is Opened || a[j] is Refused {
            assert(x[i] == raw1(h, a[i]) && x[j] == raw1(h, a[j]));
            assert(seen_by(x[j], j as nat) && kept(x[j])) by {
                reveal(acts_in);
            }
            lemma_hs_same(x, y, i, j);
        }
    }
}

proof fn lemma_entry_seen(cfg: Seq<SpecCertChain>, tp: Seq<u8>, y: Seq<TlsCall>, t: int)
    requires
        acts_ok(cfg, tp, y),
        0 <= t < y.len(),
    ensures
        seen_by(y[t], t as nat),
{
    assert(may_follow(cfg, tp, y.take(t), y[t])) by {
        reveal(acts_ok);
    }
    reveal(got_ok);
    reveal(bad_ok);
    reveal(may_take);
}

/// Keys the log says are in use are.
#[verifier::spinoff_prover]
pub proof fn lemma_in_use(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, k: PacketKind)
    requires
        norm(raw(h, a)) == norm(y),
        !gone(cfg.chains, l.tp, y, k),
    ensures
        !discarded(h, cfg, l, a, k),
{
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    if k is Initial && discarded(h, cfg, l, a, k) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
        let pn = a[i]->Opened_p.pn;
        assert(was_opened(a, PacketKind::Handshake, pn));
        lemma_opened_raw(h, a, PacketKind::Handshake, pn);
        lemma_got_same(raw(h, a), y, PacketKind::Handshake);
        assert(was_got(raw(h, a), PacketKind::Handshake, pn));
        assert(was_got(y, PacketKind::Handshake, pn));
    }
}

/// The packet an entry says may be taken is one the life may take, and `unprotected` is what the entry's `removed` is.
#[verifier::spinoff_prover]
proof fn lemma_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, m: int, at: int, off: nat, gen: nat, s: nat, t: nat,
    p: SpecPlain, key: SpecKeyPair)
    requires
        acts_ok(cfg.chains, l.tp, log),
        l.odcid == odcid_of(log),
        0 < m <= log.len(),
        norm(raw(h, a)) == norm(log.take(m)),
        since_ok(h, a, a.len() as int, at, s),
        t <= m,
        count(raw(h, a).take(s as int)) == count(log.take(m).take(t as int)),
        may_take(cfg.chains, l.tp, log.take(m), ev_data(h[at]), off, gen, t, p, key),
    ensures
        taken_heard(h, cfg, l, a, at, off, gen, s, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(s as int), p.kind)) == removed(
            log.take(m),
            ev_data(h[at]),
            off,
            t,
            p.kind,
            key,
        ),
{
    let (x, y, d, k) = (raw(h, a), log.take(m), ev_data(h[at]), p.kind);
    reveal(may_take);
    let (a0, y0) = (a.take(s as int), y.take(t as int));
    lemma_raw_take(h, a, s as int);
    lemma_same_seen(x, y, s as int, t as int);
    lemma_packet_at(d, off);
    lemma_keys(h, cfg, l, a, log, m, k, gen, key);
    lemma_in_use(h, cfg, l, a0, y0, k);
    lemma_opened_raw(h, a, k, p.pn);
    lemma_got_same(x, y, k);
    assert(was_got(x, k, p.pn) == was_got(y, k, p.pn));
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, x, y);
    lemma_largest_raw(h, a0, k);
    lemma_got_same(raw(h, a0), y0, k);
    let lg = largest_got(y0, k);
    lemma_unprotect_same(h, cfg, l, a, d, off, k, gen, lg, key);
}

proof fn lemma_unprotect_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, k: PacketKind, g: nat, lg: Option<u64>,
    key: SpecKeyPair)
    requires
        keys_of(h, cfg, l, a, k, g) == Some(key),
    ensures
        unprotected(h, cfg, l, a, d, off, k, g, lg) == quic::api_spec::opened::unprotected_at(d, off, k, key, lg),
{
    let x = Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None });
    let y = Seq::new(3, |i: int| if i == space_idx(k) { Some(key) } else { None });
    assert(x =~= y);
}

/// One act, from the entry it is.
#[verifier::spinoff_prover]
proof fn lemma_act_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, i: int)
    requires
        told_by(h, cfg.chains, l, log),
        0 <= i < l.acts.len(),
        l.acts[i] matches Act::Tls { rand, .. } ==> tick_of(h, rand) > 0,
    ensures
        match l.acts[i] {
            Act::Opened { at, off, gen, seen, p } => opened_heard(h, cfg, l, l.acts.take(i), at, off, gen, seen, p),
            Act::Refused { at, off, gen, seen, p, code } => refused_heard(h, cfg, l, l.acts.take(i), at, off, gen, seen, p, code),
            Act::Tls { level, data, rand } => tls_heard(h, cfg, l, l.acts.take(i), level, data, rand),
            _ => true,
        },
{
    hide(taken_heard);
    hide(unprotected);
    hide(removed);
    hide(tls_heard);
    reveal(told_by);
    reveal(acts_in);
    let (x, a) = (raw(h, l.acts), l.acts.take(i));
    let e = l.acts[i];
    assert(x[i] == raw1(h, e));
    if e is Opened || e is Refused || e is Tls {
        let m = lemma_twin(x, log, i);
        lemma_raw_take(h, l.acts, i);
        let y = log.take(m);
        assert(m > 0 && may_follow(cfg.chains, l.tp, y, log[m])) by {
            reveal(acts_ok);
        }
        match e {
            Act::Opened { at, off, gen, seen: s, p } => {
                assert(since_ok(h, a, i, at, s));
                let t = log[m]->Got_seen;
                reveal(got_ok);
                let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg.chains, l.tp, y, ev_data(h[at]), off, gen, t, p, key) && (removed(
                    y,
                    ev_data(h[at]),
                    off,
                    t,
                    p.kind,
                    key,
                ) matches Ok((Some(q), _)) && q == p);
                assert(t <= m) by { reveal(may_take) }
                lemma_taken(h, cfg, l, a, log, m, at, off, gen, s, t, p, key);
            },
            Act::Refused { at, off, gen, seen: s, p, code } => {
                assert(since_ok(h, a, i, at, s));
                let t = log[m]->Bad_seen;
                reveal(bad_ok);
                let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg.chains, l.tp, y, ev_data(h[at]), off, gen, t, p, key) && is_bad(
                    removed(y, ev_data(h[at]), off, t, p.kind, key),
                    gen,
                    code,
                    p,
                );
                assert(t <= m) by { reveal(may_take) }
                lemma_taken(h, cfg, l, a, log, m, at, off, gen, s, t, p, key);
            },
            Act::Tls { rand, .. } => lemma_tls_heard(h, cfg, l, a, y, log[m], rand),
            _ => {},
        }
    }
}

pub proof fn lemma_acts_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>)
    requires
        told_by(h, cfg.chains, l, log),
        all_came(h, cfg, l),
    ensures
        acts_heard(h, cfg, l),
{
    hide(opened_heard);
    hide(refused_heard);
    hide(tls_heard);
    reveal(acts_heard);
    lemma_came_ticks(h, cfg, l);
    assert forall|i: int| 0 <= i < l.acts.len() implies match #[trigger] l.acts[i] {
        Act::Opened { at, off, gen, seen, p } => opened_heard(h, cfg, l, l.acts.take(i), at, off, gen, seen, p),
        Act::Refused { at, off, gen, seen, p, code } => refused_heard(h, cfg, l, l.acts.take(i), at, off, gen, seen, p, code),
        Act::Tls { level, data, rand } => tls_heard(h, cfg, l, l.acts.take(i), level, data, rand),
        _ => true,
    } by {
        lemma_act_heard(h, cfg, l, log, i);
    }
}

// ---- the key generations ---------------------------------------------------------------------------------------------------

/// Where `n` entries were kept, when at least so many are.
proof fn lemma_count_reach(x: Seq<TlsCall>, n: nat) -> (s: int)
    requires
        n <= count(x),
    ensures
        0 <= s <= x.len(),
        count(x.take(s)) == n,
    decreases x.len(),
{
    if n == count(x) {
        assert(x.take(x.len() as int) =~= x);
        x.len() as int
    } else {
        let y = x.drop_last();
        let s = lemma_count_reach(y, n);
        assert(x.take(s) =~= y.take(s));
        s
    }
}

/// A datagram in which the client began the generation `g`, as the connection's log has it, is so by the acts.
#[verifier::spinoff_prover]
pub proof fn lemma_began(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, at: int, g: nat)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, log),
        0 <= at < h.len() && h[at] is Recv,
        ev_now(h[at]) <= time_of(h, a),
        began(log, ev_data(h[at]), g),
    ensures
        exists|off: nat, seen: nat| #[trigger] authentic(h, cfg, l, a, at, off, seen, g),
{
    hide(unprotected);
    let (d, k, x) = (ev_data(h[at]), PacketKind::OneRtt, raw(h, a));
    reveal(told_by);
    reveal(began);
    let (off, t, key) = choose|off: nat, t: nat, key: SpecKeyPair| #[trigger] began_at(log, d, g, off, t, key);
    let y0 = log.take(t as int);
    lemma_count_mono(log, t as int, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
    lemma_norm_len(x);
    lemma_norm_len(log);
    let s = lemma_count_reach(x, count(y0));
    lemma_same_seen(x, log, s, t as int);
    lemma_raw_take(h, a, s);
    lemma_packet_at(d, off);
    assert(log.len() > 0) by {
        reveal(acts_ok);
    }
    lemma_keys(h, cfg, l, a, log, log.len() as int, k, g, key);
    lemma_largest_raw(h, a.take(s), k);
    lemma_got_same(raw(h, a.take(s)), y0, k);
    lemma_unprotect_same(h, cfg, l, a, d, off, k, g, largest_got(y0, k), key);
    assert(authentic(h, cfg, l, a, at, off, s as nat, g));
}

/// No 1-RTT packet opened has a newer generation than the log's.
#[verifier::spinoff_prover]
pub proof fn lemma_gen_got(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, top: nat)
    requires
        told_by(h, cfg.chains, l, log),
        gens_by(Seq::empty(), log, top),
    ensures
        gen_got(l.acts) <= top,
{
    let (a, x) = (l.acts, raw(h, l.acts));
    assert(norm(x) == norm(log)) by {
        reveal(told_by);
    }
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } ==> p.kind is OneRtt ==> gen <= top) by {
        if a[i] is Opened {
            assert(x[i] == raw1(h, a[i]));
            let m = lemma_twin(x, log, i);
            assert(gen_by(log[m], top)) by {
                reveal(gens_by);
            }
        }
    }
    lemma_gen_top(a, top);
}

proof fn lemma_gen_top(a: Seq<Act>, top: nat)
    requires
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } ==> p.kind is OneRtt ==> gen <= top),
    ensures
        gen_got(a) <= top,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[a.len() - 1] == a.last());
        assert forall|i: int| 0 <= i < a.drop_last().len() implies ((#[trigger] a.drop_last()[i]) matches Act::Opened { gen, p, .. } ==> p.kind is OneRtt
            ==> gen <= top) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_gen_top(a.drop_last(), top);
    }
}

/// The handshake is complete by the acts when TLS says so.
pub proof fn lemma_hs_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        quictls::api_spec::qs_tls::ran_ok(q.log, q.tls),
        q.tls.hs.phase is Complete,
    ensures
        hs_complete(h, cfg, l, a),
{
    reveal(told_by);
    quictls::api_spec::qs_link::lemma_ran_done(q);
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), q.log);
}

} // verus!
