//! Which keys a connection holds: each install of TLS's traffic secrets is an entry of the ghost TLS log, a
//! level has one entry at most in the connection's life, and the Handshake and 1-RTT keys held are those of their level's
//! entry. So a key is TLS's own, never replaced and, once forgotten, never installed again.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_kp::sec_next;
use crate::glue::*;
use crate::keys::*;
use quic::aead::SpecKeyPair;
use tls::api_spec::SpecTls;
use tls::config::SpecCertChain;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::*;

verus! {

/// Entry `i` of the log installs level `l`'s keys.
pub open spec fn installs(log: Seq<TlsCall>, i: int, l: Level) -> bool {
    0 <= i < log.len() && (log[i] matches TlsCall::Installed { level, .. } && level == l)
}

/// Level `l`'s keys were installed at some time.
#[verifier::opaque]
pub open spec fn installed(log: Seq<TlsCall>, l: Level) -> bool {
    exists|i: int| #[trigger] installs(log, i, l)
}

/// `n` is `o` and later entries.
#[verifier::opaque]
pub open spec fn log_ext(o: Seq<TlsCall>, n: Seq<TlsCall>) -> bool {
    &&& o.len() <= n.len()
    &&& forall|i: int| 0 <= i < o.len() ==> n[i] == #[trigger] o[i]
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.1
//# The keys used for packet protection are computed from the TLS secrets
//# using the KDF provided by TLS.
/// The packet keys of an install: the client's secret's to receive, the server's to send.
pub open spec fn entry_keys(e: TlsCall) -> SpecKeyPair {
    SpecKeyPair { rx: rfc_packet_keys(e->client), tx: rfc_packet_keys(e->server) }
}

/// Each level installed at most once, from the secrets of a flight on the server's own certificates and parameters, and the
/// Handshake and 1-RTT keys held are the installed ones.
#[verifier::opaque]
pub open spec fn held_ok(
    log: Seq<TlsCall>,
    keys: Seq<Option<SpecKeyPair>>,
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
) -> bool {
    &&& forall|i: int, j: int, l: Level| #[trigger] installs(log, i, l) && #[trigger] installs(log, j, l) ==> i == j
    &&& forall|i: int, l: Level| #[trigger]
        installs(log, i, l) ==> !(l is Initial) && secrets_of_flight(cfg, tp, l, log[i]->client, log[i]->server)
    &&& keys[1] matches Some(k) ==> exists|i: int| #[trigger] installs(log, i, Level::Handshake) && k == entry_keys(log[i])
    &&& keys[2] matches Some(k) ==> exists|i: int| #[trigger] installs(log, i, Level::OneRtt) && k == entry_keys(log[i])
}

/// `k` and `s` (the next phase's secrets) are the 1-RTT entry's: phase 0 starts there.
#[verifier::opaque]
pub open spec fn one_rtt_from(log: Seq<TlsCall>, k: SpecKeyPair, s: (Seq<u8>, Seq<u8>)) -> bool {
    exists|i: int| #[trigger] installs(log, i, Level::OneRtt) && k == entry_keys(log[i])
        && s == sec_next((log[i]->client, log[i]->server))
}

/// Nothing is installed before TLS has left its ClientHello phases.
#[verifier::opaque]
pub open spec fn unkeyed_ok(log: Seq<TlsCall>, p: SpecPhase) -> bool {
    spec_rank(p) >= 2 ==> forall|l: Level| !#[trigger] installed(log, l)
}

/// The secrets of TLS's batch `dv`, whose call left TLS at `t` with the log `log`: the connection's first ones, once per level.
#[verifier::opaque]
pub open spec fn secrets_new(log: Seq<TlsCall>, t: SpecTls, dv: Seq<SpecTlsEvent>) -> bool {
    &&& forall|i: int|
        0 <= i < dv.len() ==> (#[trigger] dv[i] matches SpecTlsEvent::Secrets { level, client, server } ==> {
            &&& spec_rank(t.hs.phase) <= 1
            &&& forall|l: Level| !#[trigger] installed(log, l)
            &&& !(level is Initial)
            &&& secrets_of_flight(t.cfg, t.tp, level, client, server)
        })
    &&& forall|i: int, j: int, l: Level|
        0 <= i < dv.len() && 0 <= j < dv.len() && #[trigger] spec_secrets_level(dv[i], l) && #[trigger] spec_secrets_level(
            dv[j],
            l,
        ) ==> i == j
}

/// The first `i` events of `dv` applied from log `o`: a level is installed if it was, or if one of them gave its secrets.
#[verifier::opaque]
pub open spec fn batch_installs(o: Seq<TlsCall>, n: Seq<TlsCall>, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    forall|l: Level| #[trigger]
        installed(n, l) ==> installed(o, l) || exists|j: int| 0 <= j < i && #[trigger] spec_secrets_level(dv[j], l)
}

// ---- the log grows ---------------------------------------------------------------------------------------------------

pub proof fn lemma_ext_refl(a: Seq<TlsCall>)
    ensures
        log_ext(a, a),
{
    reveal(log_ext);
}

pub proof fn lemma_ext_trans(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        log_ext(a, b),
        log_ext(b, c),
    ensures
        log_ext(a, c),
{
    reveal(log_ext);
    assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {
        assert(b[i] == a[i]);
    }
}

pub proof fn lemma_ext_push(a: Seq<TlsCall>, e: TlsCall)
    ensures
        log_ext(a, a.push(e)),
{
    reveal(log_ext);
}

/// What was installed stays so.
pub proof fn lemma_ext_installed(a: Seq<TlsCall>, b: Seq<TlsCall>, l: Level)
    requires
        log_ext(a, b),
        installed(a, l),
    ensures
        installed(b, l),
{
    reveal(log_ext);
    reveal(installed);
    let i = choose|i: int| #[trigger] installs(a, i, l);
    assert(b[i] == a[i]);
    assert(installs(b, i, l));
}

pub proof fn lemma_ext_from(a: Seq<TlsCall>, b: Seq<TlsCall>, k: SpecKeyPair, s: (Seq<u8>, Seq<u8>))
    requires
        log_ext(a, b),
        one_rtt_from(a, k, s),
    ensures
        one_rtt_from(b, k, s),
{
    reveal(log_ext);
    reveal(one_rtt_from);
    let i = choose|i: int| #[trigger] installs(a, i, Level::OneRtt) && k == entry_keys(a[i])
        && s == sec_next((a[i]->client, a[i]->server));
    assert(b[i] == a[i]);
    assert(installs(b, i, Level::OneRtt));
}

/// Another kind of entry installs nothing.
pub proof fn lemma_push_other(a: Seq<TlsCall>, e: TlsCall)
    requires
        !(e is Installed),
    ensures
        log_ext(a, a.push(e)),
        forall|i: int, l: Level| #[trigger] installs(a.push(e), i, l) <==> installs(a, i, l),
        forall|l: Level| #[trigger] installed(a.push(e), l) <==> installed(a, l),
{
    lemma_ext_push(a, e);
    let b = a.push(e);
    assert forall|i: int, l: Level| #[trigger] installs(b, i, l) <==> installs(a, i, l) by {
        if 0 <= i < a.len() {
            assert(b[i] == a[i]);
        }
    }
    reveal(installed);
    assert forall|l: Level| #[trigger] installed(b, l) <==> installed(a, l) by {
        if installed(a, l) {
            let i = choose|i: int| #[trigger] installs(a, i, l);
            assert(installs(b, i, l));
        }
        if installed(b, l) {
            let i = choose|i: int| #[trigger] installs(b, i, l);
            assert(installs(a, i, l));
        }
    }
}

/// Such an entry keeps every clause.
pub proof fn lemma_other_kept(a: Seq<TlsCall>, e: TlsCall, keys: Seq<Option<SpecKeyPair>>, cfg: Seq<SpecCertChain>, tp: Seq<u8>)
    requires
        !(e is Installed),
    ensures
        log_ext(a, a.push(e)),
        held_ok(a, keys, cfg, tp) ==> held_ok(a.push(e), keys, cfg, tp),
        installed(a.push(e), Level::OneRtt) == installed(a, Level::OneRtt),
        installed(a.push(e), Level::Handshake) == installed(a, Level::Handshake),
        forall|p: SpecPhase| #[trigger] unkeyed_ok(a, p) ==> unkeyed_ok(a.push(e), p),
        forall|t: SpecTls, dv: Seq<SpecTlsEvent>| #[trigger] secrets_new(a, t, dv) ==> secrets_new(a.push(e), t, dv),
{
    let b = a.push(e);
    lemma_push_other(a, e);
    assert forall|i: int, l: Level| #[trigger] installs(a, i, l) implies b[i] == a[i] by {}
    if held_ok(a, keys, cfg, tp) {
        reveal(held_ok);
        if keys[1] is Some {
            let i = choose|i: int| #[trigger] installs(a, i, Level::Handshake) && keys[1]->Some_0 == entry_keys(a[i]);
            assert(installs(b, i, Level::Handshake));
        }
        if keys[2] is Some {
            let i = choose|i: int| #[trigger] installs(a, i, Level::OneRtt) && keys[2]->Some_0 == entry_keys(a[i]);
            assert(installs(b, i, Level::OneRtt));
        }
        assert forall|i: int, l: Level| #[trigger] installs(b, i, l) implies !(l is Initial) && secrets_of_flight(
            cfg,
            tp,
            l,
            b[i]->client,
            b[i]->server,
        ) by {
            assert(installs(a, i, l));
        }
        assert forall|i: int, j: int, l: Level| #[trigger] installs(b, i, l) && #[trigger] installs(b, j, l) implies i
            == j by {
            assert(installs(a, i, l) && installs(a, j, l));
        }
    }
    reveal(unkeyed_ok);
    reveal(secrets_new);
}

/// Nothing logged and no Handshake or 1-RTT key: `held_ok`, and nothing installed.
pub proof fn lemma_held_start(keys: Seq<Option<SpecKeyPair>>, cfg: Seq<SpecCertChain>, tp: Seq<u8>)
    requires
        keys[1] is None,
        keys[2] is None,
    ensures
        held_ok(Seq::empty(), keys, cfg, tp),
        forall|l: Level| !#[trigger] installed(Seq::empty(), l),
{
    reveal(held_ok);
    reveal(installed);
}

/// The same installs under other keys: the Handshake and 1-RTT ones kept or forgotten.
pub proof fn lemma_held_forget(
    log: Seq<TlsCall>,
    k0: Seq<Option<SpecKeyPair>>,
    k1: Seq<Option<SpecKeyPair>>,
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
)
    requires
        held_ok(log, k0, cfg, tp),
        k1[1] == k0[1] || k1[1] is None,
        k1[2] == k0[2] || k1[2] is None,
    ensures
        held_ok(log, k1, cfg, tp),
{
    reveal(held_ok);
}

/// Level `l`'s first install.
#[verifier::spinoff_prover]
pub proof fn lemma_install(
    a: Seq<TlsCall>,
    k0: Seq<Option<SpecKeyPair>>,
    l: Level,
    client: Seq<u8>,
    server: Seq<u8>,
    k1: Seq<Option<SpecKeyPair>>,
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
)
    requires
        !installed(a, l),
        !(l is Initial),
        secrets_of_flight(cfg, tp, l, client, server),
        k1[1] == (if l is Handshake {
            Some(entry_keys(TlsCall::Installed { level: l, client, server }))
        } else {
            k0[1]
        }),
        k1[2] == (if l is OneRtt {
            Some(entry_keys(TlsCall::Installed { level: l, client, server }))
        } else {
            k0[2]
        }),
    ensures
        ({
            let b = a.push(TlsCall::Installed { level: l, client, server });
            &&& log_ext(a, b)
            &&& held_ok(a, k0, cfg, tp) ==> held_ok(b, k1, cfg, tp)
            &&& forall|m: Level| #[trigger] installed(b, m) <==> m == l || installed(a, m)
            &&& l is OneRtt ==> one_rtt_from(b, k1[2]->Some_0, sec_next((client, server)))
        }),
{
    let e = TlsCall::Installed { level: l, client, server };
    let b = a.push(e);
    let n = a.len() as int;
    lemma_ext_push(a, e);
    assert(b[n] == e);
    assert(installs(b, n, l));
    assert forall|i: int, m: Level| #[trigger] installs(b, i, m) <==> (i == n && m == l) || installs(a, i, m) by {
        if 0 <= i < n {
            assert(b[i] == a[i]);
        }
    }
    assert forall|m: Level| #[trigger] installed(b, m) <==> m == l || installed(a, m) by {
        reveal(installed);
        if m != l && installed(a, m) {
            let i = choose|i: int| #[trigger] installs(a, i, m);
            assert(installs(b, i, m));
        }
        if m != l && installed(b, m) {
            let i = choose|i: int| #[trigger] installs(b, i, m);
            assert(installs(a, i, m));
        }
    }
    reveal(one_rtt_from);
    if held_ok(a, k0, cfg, tp) {
        reveal(held_ok);
        assert forall|i: int| !#[trigger] installs(a, i, l) by {
            reveal(installed);
        }
        if k0[1] is Some && !(l is Handshake) {
            let i = choose|i: int| #[trigger] installs(a, i, Level::Handshake) && k0[1]->Some_0 == entry_keys(a[i]);
            assert(b[i] == a[i] && installs(b, i, Level::Handshake));
        }
        if k0[2] is Some && !(l is OneRtt) {
            let i = choose|i: int| #[trigger] installs(a, i, Level::OneRtt) && k0[2]->Some_0 == entry_keys(a[i]);
            assert(b[i] == a[i] && installs(b, i, Level::OneRtt));
        }
        assert forall|i: int, j: int, m: Level| #[trigger] installs(b, i, m) && #[trigger] installs(b, j, m) implies i
            == j by {}
        assert forall|i: int, m: Level| #[trigger] installs(b, i, m) implies !(m is Initial) && secrets_of_flight(
            cfg,
            tp,
            m,
            b[i]->client,
            b[i]->server,
        ) by {
            if i < n {
                assert(installs(a, i, m) && b[i] == a[i]);
            }
        }
    }
}

// ---- TLS's batch -----------------------------------------------------------------------------------------------------

/// TLS's step gives secrets only from a ClientHello phase, before any install (`theorem_secrets_once`).
pub proof fn lemma_secrets_new(log: Seq<TlsCall>, t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        unkeyed_ok(log, t.hs.phase),
    ensures
        ({
            let (s2, res) = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
            &&& unkeyed_ok(log, s2.phase)
            &&& res matches Ok(evs) ==> secrets_new(log, SpecTls { hs: s2, ..t }, evs)
        }),
{
    hide(spec_on_crypto);
    reveal(unkeyed_ok);
    reveal(secrets_new);
    theorem_event_discipline(t.cfg, t.tp, t.hs, l, data, rand);
    theorem_secrets_once(t.cfg, t.tp, t.hs, l, data, rand);
}

/// The batch's secrets at `i` are of a level not installed yet.
pub proof fn lemma_batch_secret(o: Seq<TlsCall>, n: Seq<TlsCall>, t: SpecTls, dv: Seq<SpecTlsEvent>, i: int)
    requires
        secrets_new(o, t, dv),
        batch_installs(o, n, dv, i),
        0 <= i < dv.len(),
        dv[i] is Secrets,
    ensures
        spec_rank(t.hs.phase) <= 1,
        !installed(n, dv[i]->Secrets_level),
        !(dv[i]->Secrets_level is Initial),
        secrets_of_flight(t.cfg, t.tp, dv[i]->Secrets_level, dv[i]->client, dv[i]->server),
{
    reveal(secrets_new);
    reveal(batch_installs);
    assert(spec_secrets_level(dv[i], dv[i]->Secrets_level));
}

/// The event at `i` applied: `n1` is `n`, or `n` and an install of its secrets.
pub proof fn lemma_batch_installs(o: Seq<TlsCall>, n: Seq<TlsCall>, n1: Seq<TlsCall>, dv: Seq<SpecTlsEvent>, i: int)
    requires
        batch_installs(o, n, dv, i),
        0 <= i < dv.len(),
        forall|l: Level| #[trigger] installed(n1, l) ==> installed(n, l) || spec_secrets_level(dv[i], l),
    ensures
        batch_installs(o, n1, dv, i + 1),
{
    reveal(batch_installs);
    assert forall|l: Level| #[trigger] installed(n1, l) implies installed(o, l) || exists|j: int|
        0 <= j < i + 1 && #[trigger] spec_secrets_level(dv[j], l) by {
        if installed(n, l) && !installed(o, l) {
            let j = choose|j: int| 0 <= j < i && #[trigger] spec_secrets_level(dv[j], l);
            assert(0 <= j < i + 1 && spec_secrets_level(dv[j], l));
        } else if spec_secrets_level(dv[i], l) {
            assert(0 <= i < i + 1);
        }
    }
}

} // verus!
