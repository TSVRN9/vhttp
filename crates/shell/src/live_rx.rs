//! Each packet a life opened is of a space whose keys were in use after the acts before it, those of its own datagram too (`opened_live`;
//! RFC 9001 §4.9.1, §4.9.2). `taken_ok` says it of the acts when the datagram was taken up.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::credit::lemma_pkts_norm;
use crate::exact::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::home_unit::*;
use crate::woven::*;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_pkts, lemma_got_push};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::gone_told;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::{initials_early, refused_early, refused_unclosed, unclosed_pkts};
use quictls::glue::TlsCall;

verus! {

#[verifier::opaque]
pub open spec fn opened_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Opened ==> !discarded(h, cfg, l, a.take(i), a[i]->Opened_p.kind)
}

/// From the log.
#[verifier::spinoff_prover]
pub proof fn lemma_told_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>)
    requires
        told_by(h, cfg.chains, l, log),
        initials_early(got_pkts(log)),
    ensures
        opened_live(h, cfg, l, l.acts),
{
    reveal(told_by);
    reveal(opened_live);
    assert forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Opened implies !discarded(h, cfg, l, l.acts.take(i), l.acts[i]->Opened_p.kind) by {
        let x = raw(h, l.acts);
        assert(x[i] == raw1(h, l.acts[i]));
        let m = lemma_twin(x, log, i);
        lemma_raw_take(h, l.acts, i);
        quictls::api_spec::qs_early::lemma_got_live(cfg.chains, l.tp, log, m);
        lemma_in_use(h, cfg, l, l.acts.take(i), log.take(m), l.acts[i]->Opened_p.kind);
    }
}

/// So is each refused one's.
#[verifier::spinoff_prover]
pub proof fn lemma_told_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, i: int)
    requires
        told_by(h, cfg.chains, l, log),
        refused_early(log),
        0 <= i < l.acts.len(),
        l.acts[i] is Refused,
    ensures
        !discarded(h, cfg, l, l.acts.take(i), l.acts[i]->Refused_p.kind),
{
    reveal(told_by);
    reveal(acts_in);
    let x = raw(h, l.acts);
    assert(x[i] == raw1(h, l.acts[i]));
    let m = lemma_twin(x, log, i);
    lemma_raw_take(h, l.acts, i);
    quictls::api_spec::qs_early::lemma_bad_live(cfg.chains, l.tp, log, m);
    lemma_in_use(h, cfg, l, l.acts.take(i), log.take(m), l.acts[i]->Refused_p.kind);
}

/// None of the packets opened before it closed the connection (`refused_unclosed`).
#[verifier::spinoff_prover]
pub proof fn lemma_told_unclosed(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, i: int) -> (m: int)
    requires
        told_by(h, cfg.chains, l, log),
        refused_unclosed(log),
        0 <= i < l.acts.len(),
        l.acts[i] is Refused,
    ensures
        last_close(frames_in(h, l.acts.take(i))) is None,
        0 <= m < log.len(),
        log[m] is Bad,
{
    reveal(told_by);
    reveal(acts_in);
    let x = raw(h, l.acts);
    assert(x[i] == raw1(h, l.acts[i]));
    let m = lemma_twin(x, log, i);
    lemma_raw_take(h, l.acts, i);
    let a = l.acts.take(i);
    lemma_pkts_norm(raw(h, a));
    lemma_pkts_norm(log.take(m));
    lemma_got_unclosed(h, a);
    m
}

/// The frames of the packets opened, by their entries.
proof fn lemma_got_unclosed(h: Seq<Ev>, a: Seq<Act>)
    requires
        unclosed_pkts(got_pkts(raw(h, a))),
    ensures
        last_close(frames_in(h, a)) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        let (x, y) = (raw(h, b), raw(h, a));
        assert(y =~= x.push(raw1(h, a.last())));
        lemma_got_push(x, raw1(h, a.last()));
        assert forall|m: int, v: int| 0 <= m < got_pkts(x).len() && 0 <= v < got_pkts(x)[m].frames.len() implies !(#[trigger] got_pkts(x)[m].frames[v]
            is ConnectionClose) by {
            assert(got_pkts(x)[m] == got_pkts(y)[m]);
        }
        lemma_got_unclosed(h, b);
        if let Act::Opened { at, p, .. } = a.last() {
            let fs = frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
            let g = frames_in(h, b);
            let k = got_pkts(y).len() - 1;
            assert(got_pkts(y)[k] == p);
            assert forall|j: int| g.len() <= j < (g + fs).len() implies !((#[trigger] (g + fs)[j]).f is ConnectionClose) by {
                assert((g + fs)[j].f == got_pkts(y)[k].frames[j - g.len()]);
            }
            crate::close_said::lemma_last_take(g + fs, g.len() as int);
            assert((g + fs).take(g.len() as int) =~= g);
        } else {
            assert(frames_in(h, a) =~= frames_in(h, b));
        }
    }
}

/// Acts that differ in recovery's alone discard the same keys, in lives with the same transport parameters.
#[verifier::spinoff_prover]
pub proof fn lemma_blind_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        strip(a) == strip(b),
        l.tp == m.tp,
        discarded(h, cfg, m, b, k),
    ensures
        discarded(h, cfg, l, a, k),
{
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, m, l, b);
    if k is Initial {
        let u = choose|u: int| 0 <= u < b.len() && ((#[trigger] b[u]) matches Act::Opened { p, .. } && p.kind is Handshake);
        let v = lemma_place(a, b, u);
        assert(a[v] is Opened);
    }
}

/// Recovery's acts do not matter.
#[verifier::spinoff_prover]
pub proof fn lemma_blind_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>)
    requires
        opened_live(h, cfg, m, m.acts),
        strip(a) == strip(m.acts),
        l.tp == m.tp,
    ensures
        opened_live(h, cfg, l, a),
{
    reveal(opened_live);
    assert forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Opened implies !discarded(h, cfg, l, a.take(i), a[i]->Opened_p.kind) by {
        let n = lemma_place(m.acts, a, i);
        let (b, c, k) = (a.take(i), m.acts.take(n), a[i]->Opened_p.kind);
        assert(m.acts[n] is Opened && m.acts[n]->Opened_p == a[i]->Opened_p);
        lemma_blind_tls(h, cfg, l, m, b);
        lemma_blind_tls(h, cfg, m, m, c);
        if k is Initial && discarded(h, cfg, l, b, k) {
            let u = choose|u: int| 0 <= u < b.len() && ((#[trigger] b[u]) matches Act::Opened { p, .. } && p.kind is Handshake);
            let v = lemma_place(c, b, u);
            assert(c[v] is Opened);
        }
    }
}

/// At a view, of a life whose connection is open.
#[verifier::spinoff_prover]
pub proof fn lemma_view_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        l.tp == w.ls[w.who[c]].tp,
        gone_told(s.slots[c].q),
    ensures
        opened_live(h, cfg, l, fs[w.who[c]]),
{
    let j = w.who[c];
    let (a, m, q) = (fs[j], w.ls[j], s.slots[c].q);
    assert(strip(a) == strip(m.acts)) by {
        reveal(wholes);
    }
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(m.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    }
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    assert(initials_early(got_pkts(q.log))) by {
        reveal(gone_told);
    }
    lemma_told_live(h, cfg, m, q.log);
    lemma_blind_live(h, cfg, l, m, a);
}

} // verus!
