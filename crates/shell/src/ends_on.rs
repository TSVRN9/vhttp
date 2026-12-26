//! D2 over the server's own lives (`master::errors_end`): once a packet was refused, or TLS or the client's transport parameters broke a
//! rule, a life sends nothing but its close. Behind each datagram there is a connection (`grounds.rs`), and if the datagram has another
//! frame the record of that connection was `clean`; what the acts say must end the life would be in that record (the converse of
//! `tls_judged.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::lives_are;
use crate::fed::*;
use crate::grounds::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::tls_judged::*;
use crate::tp_ids::ids_told;
use crate::why_run::*;
use quic::codes::*;
use quic::datagram::SpecOutPacket;
use quic::payload::PacketKind;
use quic::reassembly::{lemma_received_push, rfc_received};
use quic::tp::rfc_transport_params;
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_ensures::v_report_code;
use quictls::api_spec::qs_fed::level_left;
use quictls::api_spec::qs_link::{ends_told, none_refused, pkts_told};
use quictls::api_spec::qs_tls::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::tls_broke::*;
use quictls::glue::{level_kind, TlsCall};
use tls::config::SpecCertChain;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::*;

verus! {

/// The bytes of a chunk arrived.
proof fn lemma_chunk_in(x: Seq<(nat, Seq<u8>)>, i: int, p: nat)
    requires
        0 <= i < x.len(),
        x[i].0 <= p < x[i].0 + x[i].1.len(),
    ensures
        rfc_received(x).contains_key(p),
    decreases x.len(),
{
    let q = x.drop_last();
    lemma_received_push(q, x.last().0, x.last().1);
    assert(q.push(x.last()) =~= x);
    if i < q.len() {
        lemma_chunk_in(q, i, p);
    }
}

/// A level's secrets are an event's.
proof fn lemma_secrets_at(ev: Seq<SpecTlsEvent>, lv: Level) -> (i: int)
    requires
        secrets(ev, lv) is Some,
    ensures
        0 <= i < ev.len(),
        spec_secrets_level(ev[i], lv),
    decreases ev.len(),
{
    if spec_secrets_level(ev.last(), lv) {
        ev.len() - 1
    } else {
        lemma_secrets_at(ev.drop_last(), lv)
    }
}

/// CRYPTO bytes left behind at `lv` in the acts are so in the log.
#[verifier::spinoff_prover]
proof fn lemma_left_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, lv: Level)
    requires
        norm(raw(h, a)) == norm(y),
        lv is Initial || lv is Handshake,
        level_over(h, cfg, l, a, lv),
        spec_reader(tls(h, cfg, l, a).0, lv).len() > 0 || crypto_past(h, a, kind_at(lv), tls_fed(a, lv)),
    ensures
        left_unread(cfg.chains, l.tp, y, lv),
{
    hide(spec_on_crypto);
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    let (x, k) = (raw(h, a), kind_at(lv));
    assert(level_left(cfg.chains, l.tp, y, lv)) by {
        reveal(level_left);
        if lv is Initial {
            let i = lemma_secrets_at(tls(h, cfg, l, a).1, Level::Handshake);
            assert(spec_secrets_level(tls_fold(cfg.chains, l.tp, y).1[i], Level::Handshake));
        }
    }
    if spec_reader(tls_fold(cfg.chains, l.tp, y).0, lv).len() == 0 {
        lemma_crypto_norm(x, k);
        lemma_crypto_norm(y, k);
        lemma_read_norm(x, lv);
        lemma_read_norm(y, lv);
        lemma_crypto_raw(h, a, k);
        lemma_read_raw(h, a, lv);
        let xs = got_crypto(y, k);
        let n = read_of(y, lv).len();
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1.len() > 0 && xs[i].0 + xs[i].1.len() > n;
        let p = (xs[i].0 + xs[i].1.len() - 1) as nat;
        lemma_chunk_in(xs, i, p);
        assert(got_past(y, level_kind(lv), n));
    }
}

/// The level whose CRYPTO bytes were left behind.
#[verifier::spinoff_prover]
proof fn lemma_left_level(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (lv: Level)
    requires
        left_behind(h, cfg, l, a),
    ensures
        lv is Initial || lv is Handshake,
        level_over(h, cfg, l, a, lv),
        spec_reader(tls(h, cfg, l, a).0, lv).len() > 0 || crypto_past(h, a, kind_at(lv), tls_fed(a, lv)),
{
    hide(tls);
    hide(level_over);
    hide(crypto_past);
    let s = tls(h, cfg, l, a).0;
    if level_over(h, cfg, l, a, Level::Initial) && (s.initial.len() > 0 || crypto_past(h, a, PacketKind::Initial, tls_fed(a, Level::Initial))) {
        Level::Initial
    } else {
        Level::Handshake
    }
}

/// What must end the life is not in a clean record.
#[verifier::spinoff_prover]
pub proof fn lemma_end_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>) -> (e: u64)
    requires
        norm(raw(h, a)) == norm(y),
        a.len() > 0 ==> first_scid(a) == scid_of(y),
        must_end(h, cfg, l, a),
        !uni_ends(h, l, a),
        !req_ends(h, l, a),
        !critical_ends(h, a),
        forall|n: int| !#[trigger] act_ends(h, cfg, a, n),
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] matches Act::Refused { code, .. } && code == KEY_UPDATE_ERROR),
        a.len() > 0,
    ensures
        !none_refused(y) || tls_broke(cfg.chains, l.tp, y, scid_of(y), e),
{
    if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused;
        lemma_refused_log(h, a, y, i);
        0
    } else if left_behind(h, cfg, l, a) {
        let lv = lemma_left_level(h, cfg, l, a);
        lemma_left_log(h, cfg, l, a, y, lv);
        reveal(tls_broke);
        PROTOCOL_VIOLATION
    } else {
        lemma_end_tls(h, cfg, l, a, y)
    }
}

/// What TLS said, or the client's transport parameters.
#[verifier::spinoff_prover]
proof fn lemma_end_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>) -> (e: u64)
    requires
        norm(raw(h, a)) == norm(y),
        first_scid(a) == scid_of(y),
        ({
            let (_, ev, stop) = tls(h, cfg, l, a);
            stop is Some || (peer_params(ev) matches Some(b) && match rfc_transport_params(b, true) {
                Err(_) => true,
                Ok(t) => t.initial_source_connection_id != Some(first_scid(a)),
            })
        }),
    ensures
        tls_broke(cfg.chains, l.tp, y, scid_of(y), e),
{
    hide(spec_on_crypto);
    hide(rfc_transport_params);
    let (_, ev, stop) = tls(h, cfg, l, a);
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    reveal(tls_broke);
    if let Some(c) = stop {
        v_report_code(c)
    } else {
        lemma_params_are(ev);
        match rfc_transport_params(peer_params(ev)->0, true) {
            Err(c) => c,
            Ok(_) => TRANSPORT_PARAMETER_ERROR,
        }
    }
}

/// A packet the acts refused is one the log refused.
pub proof fn lemma_refused_log(h: Seq<Ev>, a: Seq<Act>, y: Seq<TlsCall>, i: int)
    requires
        norm(raw(h, a)) == norm(y),
        0 <= i < a.len(),
        a[i] matches Act::Refused { code, .. } && code != KEY_UPDATE_ERROR,
    ensures
        !none_refused(y),
{
    reveal(none_refused);
    assert(raw(h, a)[i] == raw1(h, a[i]));
    let m = lemma_twin(raw(h, a), y, i);
    assert(y[m] is Bad);
}

/// No frame that must end the connection is in a clean record.
#[verifier::spinoff_prover]
proof fn lemma_no_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, q: SpecQuicServer, n: int)
    requires
        ground(h, cfg.chains, l.tp, a, ps, q),
        !only_closes(ps),
        first_scid(a) == scid_of(q.log),
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
    ensures
        !act_ends(h, cfg, a, n),
{
    hide(act_ends);
    reveal(ground);
    let v = q.h3s.conn;
    assert(crate::closing_frame::took(h, a, v.rx_log)) by {
        reveal(pkts_told);
        crate::credit::lemma_pkts_norm(raw(h, a));
        crate::credit::lemma_pkts_norm(q.log);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    reveal(ends_told);
    reveal(ids_told);
    reveal(clean);
    crate::frame_ends::lemma_none_ends(h, cfg, a, quic::rfc_conn::ends_of(v), v.rx_log, v.out_log, n);
}

/// One datagram.
#[verifier::spinoff_prover]
proof fn lemma_sent_end(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, j: int, l: Life, n: int)
    requires
        grounded(h, cfg, o, j, l, n),
        0 < n < l.acts.len(),
        l.acts[0] is Opened || l.acts[0] is Refused,
        l.acts[n] is Sent,
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
        must_end(h, cfg, l, l.acts.take(n)),
        crate::parted::wrote_on(l, l),
    ensures
        only_closes(l.acts[n]->Sent_ps),
{
    let (a, ps) = (l.acts.take(n), l.acts[n]->Sent_ps);
    assert((exists|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, a, ps, q)) && (!only_closes(ps) ==> crate::heeds::heeds(h, l, a))) by {
        reveal(grounded);
    }
    let q = choose|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, a, ps, q);
    reveal(ground);
    if !only_closes(ps) {
        assert(a[0] == l.acts[0]);
        assert(first_scid(a) == scid_of(q.log)) by {
            reveal(first_rx);
            lemma_scid_first(h, a, q.log);
        }
        assert forall|k: int| !#[trigger] act_ends(h, cfg, a, k) by {
            lemma_no_frame(h, cfg, l, a, ps, q, k);
        }
        crate::quiet_h3::lemma_quiet_judged(h, l, a, q.log);
        crate::heeds::lemma_heeds_judged(h, l, a);
        let e = lemma_end_log(h, cfg, l, a, q.log);
        assert(q.h3s.conn.v_client_scid_spec() == scid_of(q.log)) by {
            reveal(ends_told);
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(q.h3s.conn);
        }
        reveal(clean);
        assert(!tls_broke(q.tls.cfg, q.tls.tp, q.log, q.h3s.conn.v_client_scid_spec(), e));
    }
}

/// `errors_end` of every life of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_ends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        errors_end(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    let o = crate::exact::led_of(run, units, units.len() as int).0.owner;
    lemma_grounds_upto(h, cfg, run, units, units.len() as int);
    assert(life_grounded(h, cfg, o, j, l)) by {
        reveal(lives_are);
    }
    crate::reasons::lemma_began(h, cfg, ls, j);
    crate::parted::lemma_lift_goaways(h, cfg, run, units, ls, j);
    lemma_life_ends(h, cfg, o, j, l);
}

/// A life with a connection behind each datagram.
#[verifier::spinoff_prover]
proof fn lemma_life_ends(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, j: int, l: Life)
    requires
        life_grounded(h, cfg, o, j, l),
        crate::parted::wrote_on(l, l),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
    ensures
        errors_end(h, cfg, l),
{
    hide(must_end);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> (must_end(h, cfg, l, l.acts.take(n))
        ==> only_closes(ps))) by {
        assert(grounded(h, cfg, o, j, l, n));
        if l.acts[n] is Sent && must_end(h, cfg, l, l.acts.take(n)) {
            lemma_sent_end(h, cfg, o, j, l, n);
        }
    }
}

} // verus!
