//! The calls of TLS of a life (master.rs `tls_ok`, `level_over`): the CRYPTO bytes of the packets it took, at each level in order and
//! once, at a level TLS had not left. From its connection's log, whose folds over the packets and the calls `norm` keeps.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::heard::*;
use crate::heard_fold::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::theorem::*;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{lemma_contiguous_exists, rfc_carries, rfc_contiguous, rfc_prefix, rfc_received};
use quictls::api_spec::qs_acts::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_fed::level_left;
use quictls::api_spec::qs_tls::*;
#[cfg(verus_keep_ghost)]
use quictls::glue::level_kind;
use quictls::glue::TlsCall;
use quic::frame::SpecFrame;
use tls::flight::{Level, SpecTlsEvent};
use tls::server::*;

verus! {

/// `act_ok`'s clause on a call of TLS, but that bytes at 1-RTT, any of which TLS refuses (RFC 9001 §8.3), are the next of their
/// stream (docs/areas/cl-received.md).
pub open spec fn tls_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, lv: Level, data: Seq<u8>, r: int) -> bool {
    &&& 0 <= r < h.len() && h[r] is Rand && tick_of(h, r) > 0
    &&& data.len() > 0
    &&& !(lv is OneRtt) ==> tls_ok(h, a, lv, data, r)
    &&& !level_over(h, cfg, l, a, lv)
}

// ---- what `norm` keeps -------------------------------------------------------------------------------------------------

proof fn lemma_crypto_norm(x: Seq<TlsCall>, k: PacketKind)
    ensures
        got_crypto(norm(x), k) == got_crypto(x, k),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        lemma_crypto_norm(a, k);
        let f = plain(e, seen_in(a, e));
        assert(norm(a).push(f).drop_last() =~= norm(a));
        if !kept(e) {
            assert(got_crypto(a, k) + Seq::empty() =~= got_crypto(a, k));
        }
    }
}

proof fn lemma_read_norm(x: Seq<TlsCall>, l: Level)
    ensures
        read_of(norm(x), l) == read_of(x, l),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        lemma_read_norm(a, l);
        let f = plain(e, seen_in(a, e));
        assert(norm(a).push(f).drop_last() =~= norm(a));
        if !kept(e) {
            assert(read_of(a, l) + Seq::empty() =~= read_of(a, l));
        }
    }
}

// ---- the acts' folds ---------------------------------------------------------------------------------------------------

/// The CRYPTO frames of one packet.
proof fn lemma_chunks_of(g: Seq<Fr>, k: PacketKind, pk: PacketKind, pn: u64, now: u64, peer: Addr, fs: Seq<SpecFrame>)
    ensures
        crypto_chunks(g + frs(pk, pn, now, peer, fs), k) == crypto_chunks(g, k) + if pk == k {
            quic::conn::crypto_chunks(fs)
        } else {
            Seq::empty()
        },
    decreases fs.len(),
{
    let x = g + frs(pk, pn, now, peer, fs);
    if fs.len() == 0 {
        assert(x =~= g);
        assert(crypto_chunks(g, k) + Seq::empty() =~= crypto_chunks(g, k));
    } else {
        let e = fs.drop_last();
        lemma_chunks_of(g, k, pk, pn, now, peer, e);
        assert(x.drop_last() =~= g + frs(pk, pn, now, peer, e));
        assert(x.last() == (Fr { k: pk, pn, now, peer, f: fs.last() }));
        assert(crypto_chunks(x, k) =~= crypto_chunks(g, k) + if pk == k {
            quic::conn::crypto_chunks(fs)
        } else {
            Seq::empty()
        });
    }
}

proof fn lemma_crypto_raw(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    ensures
        crypto_chunks(frames_in(h, a), k) == got_crypto(raw(h, a), k),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_crypto_raw(h, b, k);
        assert(raw(h, a).drop_last() =~= raw(h, b));
        assert(raw(h, a).last() == raw1(h, a.last()));
        let g = frames_in(h, b);
        assert(got_crypto(raw(h, b), k) + Seq::empty() =~= got_crypto(raw(h, b), k));
        if let Act::Opened { at, p, .. } = a.last() {
            lemma_chunks_of(g, k, p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
        } else {
            assert(g + Seq::empty() =~= g);
        }
    }
}

proof fn lemma_read_raw(h: Seq<Ev>, a: Seq<Act>, lv: Level)
    ensures
        read_of(raw(h, a), lv).len() == tls_fed(a, lv),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_read_raw(h, b, lv);
        assert(raw(h, a).drop_last() =~= raw(h, b));
        assert(raw(h, a).last() == raw1(h, a.last()));
    }
}

/// A start of the stream the frames carry is a start of the bytes received in order.
proof fn lemma_in_order(ins: Seq<(nat, Seq<u8>)>, s: Seq<u8>, d: Seq<u8>)
    requires
        rfc_carries(ins, s + d),
    ensures
        ({
            let b = in_order_of(ins);
            s.len() + d.len() <= b.len() && d == b.subrange(s.len() as int, (s.len() + d.len()) as int)
        }),
{
    let m = rfc_received(ins);
    let n = rfc_contiguous(m);
    let x = s + d;
    lemma_contiguous_exists(m);
    if n < x.len() {
        assert(m.contains_key(n));
    }
    let b = in_order_of(ins);
    let c = b.subrange(s.len() as int, (s.len() + d.len()) as int);
    assert forall|i: int| 0 <= i < d.len() implies d[i] == #[trigger] c[i] by {
        let p = (s.len() + i) as nat;
        assert(p < x.len());
        assert(rfc_received(ins).contains_key(p));
        assert(x[p as int] == d[i]);
        assert(c[i] == b[p as int]);
    }
    assert(d =~= c);
}

/// Secrets there are, are an event.
proof fn lemma_secrets_at(ev: Seq<SpecTlsEvent>, lv: Level)
    requires
        secrets(ev, lv) is Some,
    ensures
        exists|i: int| 0 <= i < ev.len() && spec_secrets_level(#[trigger] ev[i], lv),
    decreases ev.len(),
{
    let e = ev[ev.len() - 1];
    if !spec_secrets_level(e, lv) {
        let b = ev.drop_last();
        lemma_secrets_at(b, lv);
        let i = choose|i: int| 0 <= i < b.len() && spec_secrets_level(#[trigger] b[i], lv);
        assert(ev[i] == b[i]);
    }
}

// ---- one call ----------------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_not_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, lv: Level)
    requires
        norm(raw(h, a)) == norm(y),
        !level_left(cfg.chains, l.tp, y, lv),
    ensures
        !level_over(h, cfg, l, a, lv),
{
    hide(spec_on_crypto);
    reveal(level_left);
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    if lv is Initial && level_over(h, cfg, l, a, lv) {
        lemma_secrets_at(tls(h, cfg, l, a).1, Level::Handshake);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_next_bytes(h: Seq<Ev>, a: Seq<Act>, y: Seq<TlsCall>, lv: Level, data: Seq<u8>, r: int)
    requires
        norm(raw(h, a)) == norm(y),
        next_ok(y, lv, data),
        data.len() > 0,
        0 <= r < h.len() && h[r] is Rand && tick_of(h, r) > 0,
    ensures
        tls_ok(h, a, lv, data, r),
{
    reveal(next_ok);
    let (x, k) = (raw(h, a), kind_at(lv));
    assert(k == level_kind(lv));
    lemma_crypto_norm(x, k);
    lemma_crypto_norm(y, k);
    lemma_read_norm(x, lv);
    lemma_read_norm(y, lv);
    lemma_crypto_raw(h, a, k);
    lemma_read_raw(h, a, lv);
    lemma_in_order(got_crypto(y, k), read_of(y, lv), data);
}

/// The call an entry of the log is, after the acts `a` that are the entries `y` before it.
#[verifier::spinoff_prover]
pub proof fn lemma_tls_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Seq<TlsCall>, e: TlsCall, r: int)
    requires
        norm(raw(h, a)) == norm(y),
        may_follow(cfg.chains, l.tp, y, e),
        e is Fed,
        0 <= r < h.len() && h[r] is Rand && tick_of(h, r) > 0,
    ensures
        tls_heard(h, cfg, l, a, e->Fed_level, e->Fed_data, r),
{
    let (lv, data) = (e->Fed_level, e->Fed_data);
    lemma_not_over(h, cfg, l, a, y, lv);
    if !(lv is OneRtt) {
        lemma_next_bytes(h, a, y, lv, data, r);
    }
}

} // verus!
