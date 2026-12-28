//! `heard_ok`: the lives of a run received what its connections' logs say (`heard.rs`), kept by every unit. A unit that gives a
//! connection a datagram, or the turn's random bytes, adds to its life the acts of the entries it logged (`lemma_grow`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::lives::*;
#[cfg(verus_keep_ghost)]
use crate::master::handshake::tls_rand;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::recs::addrs_grew;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::conn_paths;
use quic::codes::KEY_UPDATE_ERROR;
use quic::aead::SpecKeyPair;
use quic::datagram::{PathId, SpecPlain};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_heard::*;
use quictls::api_spec::qs_late::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_taken::first_entry;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::ran_ok;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::api_spec::qs_step::*;
use quictls::glue::TlsCall;
use tls::api_spec::SpecTls;
use tls::config::SpecCertChain;
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::{tls_fed_by, tls_run};
use tls::rfc8446_run::SpecTlsFeed;

verus! {

/// What the acts of a life are of: the connection's log, and TLS's configuration.
pub open spec fn slot_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer) -> bool {
    &&& q.tls.cfg == cfg.chains
    &&& l.tp == q.tls.tp && told_by(h, cfg.chains, l, q.log)
    // and TLS is where its calls bring it (`ran.rs`)
    &&& ran_ok(q.log, q.tls)
}

/// `h[at]` is the datagram `d`, life `j`'s.
pub open spec fn held_at(h: Seq<Ev>, owner: Map<int, int>, j: int, d: Seq<u8>, at: int) -> bool {
    0 <= at < h.len() && h[at] is Recv && ev_data(h[at]) == d && owner.contains_key(at) && owner[at] == j
}

/// `h[at]` is a datagram of life `j`'s equal to the one that slot `s` keeps, from the address of the path that one came on.
pub open spec fn kept_at(h: Seq<Ev>, owner: Map<int, int>, j: int, s: SpecSlot, at: int) -> bool {
    s.q.stash matches Some((d, p)) && held_at(h, owner, j, d, at) && s.addrs.contains_key(p) && h[at]->Recv_from == s.addrs[p]
}

/// The datagram kept for a refeed is one life `j` was sent, from the address of its path.
pub open spec fn stash_told(h: Seq<Ev>, owner: Map<int, int>, j: int, s: SpecSlot) -> bool {
    s.q.stash is Some ==> exists|at: int| #[trigger] kept_at(h, owner, j, s, at)
}

/// Life `l` received what a connection did, each packet when it may.
pub open spec fn life_told(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& all_came(h, cfg, l)
    &&& exists|log: Seq<TlsCall>| #[trigger] told_by(h, cfg.chains, l, log)
}

/// Every life received what its connection did, while a slot leads it and after.
#[verifier::opaque]
pub open spec fn heard_ok(s: SpecServer, w: World) -> bool {
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> slot_told(s.hist, s.cfg, w.ls[w.who[c]], s.slots[c].q) && stash_told(
        s.hist,
        w.owner,
        w.who[c],
        s.slots[c],
    )
    &&& forall|j: int| 0 <= j < w.ls.len() ==> life_told(s.hist, s.cfg, #[trigger] w.ls[j])
}

/// What `heard_ok` reads of a connection did not move.
pub open spec fn rx_same(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    b.log == a.log && b.tls == a.tls && b.stash == a.stash
}

/// Nor of its slot.
pub open spec fn slot_same(a: SpecSlot, b: SpecSlot) -> bool {
    rx_same(a.q, b.q) && addrs_grew(a.addrs, b.addrs)
}

/// `b` is `a` with acts that received nothing.
pub open spec fn acts_idle(a: Seq<Act>, b: Seq<Act>) -> bool {
    a.is_prefix_of(b) && forall|i: int| a.len() <= i < b.len() ==> !is_rx(#[trigger] b[i])
}

/// The random input of a unit, as TLS took it from the turn's draw `h[r]`.
pub open spec fn drew_tls(h: Seq<Ev>, r: int, rt: Seq<u8>) -> bool {
    0 <= r < h.len() && h[r] is Rand && tls_rand(h, r) == rt
}

// ---- one life ------------------------------------------------------------------------------------------------------------

/// The history a life read stays, and acts that received nothing change nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_told_idle(h: Seq<Ev>, h2: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, m: Life, log: Seq<TlsCall>)
    requires
        told_by(h, chains, l, log),
        h.is_prefix_of(h2),
        m.tp == l.tp,
        m.odcid == l.odcid,
        acts_idle(l.acts, m.acts),
    ensures
        told_by(h2, chains, m, log),
{
    reveal(told_by);
    reveal(acts_in);
    let (a, b) = (l.acts, m.acts);
    assert forall|i: int| 0 <= i < h.len() implies h[i] == h2[i] by {}
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {}
    assert(raw(h, a) =~= raw(h2, b).take(a.len() as int)) by {
        assert forall|i: int| 0 <= i < a.len() implies raw1(h, #[trigger] a[i]) == raw1(h2, b[i]) by {}
    }
    lemma_norm_idle(raw(h, a), raw(h2, b));
    assert forall|i: int| 0 <= i < b.len() implies match #[trigger] b[i] {
        Act::Opened { at, seen, .. } => since_ok(h2, b, i, at, seen),
        Act::Refused { at, seen, code, .. } => since_ok(h2, b, i, at, seen) && code != KEY_UPDATE_ERROR,
        Act::Tls { rand, .. } => 0 <= rand < h2.len() && h2[rand] is Rand,
        _ => true,
    } by {
        if i < a.len() {
            assert(a[i] == b[i]);
            match a[i] {
                Act::Opened { at, seen, .. } => { assert(since_ok(h, a, i, at, seen)); },
                Act::Refused { at, seen, .. } => { assert(since_ok(h, a, i, at, seen)); },
                _ => {},
            }
        }
    }
}

/// An entry's datagram was taken up no later than it.
pub proof fn lemma_seen_le(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, i: int)
    requires
        acts_ok(cfg, tp, log),
        0 <= i < log.len(),
    ensures
        log[i] matches TlsCall::Got { seen, .. } ==> seen <= i,
        log[i] matches TlsCall::Bad { seen, .. } ==> seen <= i,
{
    reveal(acts_ok);
    assert(may_follow(cfg, tp, log.take(i), log[i]));
    reveal(got_ok);
    reveal(bad_ok);
    reveal(may_take);
}

/// The act that entry `e` is, of the datagram `h[at]` or with the draw `h[r]`, its datagram taken up after `s` acts.
pub open spec fn act_of(e: TlsCall, at: int, r: int, s: nat) -> Act {
    match e {
        TlsCall::Got { off, gen, p, .. } => Act::Opened { at, off, gen, seen: s, p },
        TlsCall::Bad { off, gen, code, p, .. } => Act::Refused { at, off, gen, seen: s, p, code },
        TlsCall::Fed { level, data, .. } => Act::Tls { level, data, rand: r },
        _ => Act::Gone { at: 0 },
    }
}

/// Act `x` is a packet that the log names after its first `n` entries.
pub open spec fn named(log: Seq<TlsCall>, n: int, x: Act) -> bool {
    exists|k: int| n <= k < log.len() && is_entry(#[trigger] log[k], x)
}

pub open spec fn is_entry(e: TlsCall, x: Act) -> bool {
    match x {
        Act::Opened { p, .. } => e is Got && e->Got_p == p,
        Act::Refused { p, code, .. } => e is Bad && e->Bad_p == p && code != KEY_UPDATE_ERROR,
        _ => false,
    }
}

/// The acts `xs` of a step whose new entries are `log`'s after `n`: each packet one of them, and TLS's draw `h[r]`.
pub open spec fn step_acts(log: Seq<TlsCall>, n: int, r: int, xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> if let Act::Tls { rand, .. } = #[trigger] xs[i] {
        rand == r
    } else {
        named(log, n, xs[i])
    }
}

/// The act of one more entry `e`, that the logs keep.
#[verifier::spinoff_prover]
proof fn lemma_grow_one(h: Seq<Ev>, a0: Seq<Act>, ys: Seq<Act>, log0: Seq<TlsCall>, y: Seq<TlsCall>, e: TlsCall, d: Option<Seq<u8>>, rt: Seq<u8>,
    at: int, r: int, log: Seq<TlsCall>) -> (x: Act)
    requires
        log0.is_prefix_of(y),
        y.is_prefix_of(log),
        norm(raw(h, a0)) == norm(log0),
        norm(raw(h, a0 + ys)) == norm(y),
        acts_in(h, a0 + ys),
        rx_acts(ys, at),
        kept(e),
        heard(e, log0.len(), d, rt),
        d matches Some(v) ==> 0 <= at < h.len() && h[at] is Recv && ev_data(h[at]) == v,
        drew_tls(h, r, rt),
        e matches TlsCall::Got { seen, .. } ==> seen <= y.len(),
        e matches TlsCall::Bad { seen, .. } ==> seen <= y.len(),
    ensures
        norm(raw(h, (a0 + ys).push(x))) == norm(y.push(e)),
        acts_in(h, (a0 + ys).push(x)),
        rx_acts(seq![x], at),
        x matches Act::Tls { rand, .. } ==> rand == r,
        x is Tls || is_entry(e, x),
        d is None ==> x is Tls,
        x == act_of(e, at, r, seen_acts(log, log0.len() as int, e, a0.len())),
{
    let b = a0 + ys;
    let s = if e is Fed {
        0
    } else {
        let t = if e is Got { e->Got_seen } else { e->Bad_seen };
        assert(log.take(t as int) =~= y.take(t as int));
        assert(log.take(log0.len() as int) =~= log0);
        lemma_seen_at(h, a0, ys, log0, y, t, at)
    };
    let x = act_of(e, at, r, s as nat);
    lemma_norm_push(y, e);
    assert(raw(h, b.push(x)) =~= raw(h, b).push(raw1(h, x)));
    lemma_norm_push(raw(h, b), raw1(h, x));
    assert(plain(raw1(h, x), seen_in(raw(h, b), raw1(h, x))) == plain(e, seen_in(y, e)));
    lemma_in_push(h, a0, ys, x, at);
    x
}

/// What the acts `a0` were to the log `log0`, `a0` and those of the step's entries are to `log`, up to entry `n`.
#[verifier::spinoff_prover]
proof fn lemma_grow(h: Seq<Ev>, a0: Seq<Act>, log0: Seq<TlsCall>, log: Seq<TlsCall>, d: Option<Seq<u8>>, rt: Seq<u8>, at: int, r: int, n: int)
    -> (xs: Seq<Act>)
    requires
        log_by(log0, log, d, rt),
        norm(raw(h, a0)) == norm(log0),
        acts_in(h, a0),
        log0.len() <= n <= log.len(),
        d matches Some(x) ==> 0 <= at < h.len() && h[at] is Recv && ev_data(h[at]) == x,
        drew_tls(h, r, rt),
        forall|i: int| 0 <= i < log.len() ==> ((#[trigger] log[i]) matches TlsCall::Got { seen, .. } ==> seen <= i),
        forall|i: int| 0 <= i < log.len() ==> ((#[trigger] log[i]) matches TlsCall::Bad { seen, .. } ==> seen <= i),
    ensures
        norm(raw(h, a0 + xs)) == norm(log.take(n)),
        acts_in(h, a0 + xs),
        rx_acts(xs, at),
        step_acts(log, log0.len() as int, r, xs),
        d is None ==> forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Tls,
        xs == log_acts(log, log0.len() as int, n, at, r, a0.len()),
    decreases n,
{
    reveal(log_by);
    reveal(log_ext);
    if n == log0.len() {
        assert(log.take(n) =~= log0);
        assert(a0 + Seq::<Act>::empty() =~= a0);
        Seq::empty()
    } else {
        let ys = lemma_grow(h, a0, log0, log, d, rt, at, r, n - 1);
        let (b, y, e) = (a0 + ys, log.take(n - 1), log[n - 1]);
        assert(log.take(n) =~= y.push(e));
        lemma_norm_push(y, e);
        assert(heard(e, log0.len(), d, rt));
        if !kept(e) {
            ys
        } else {
            let x = lemma_grow_one(h, a0, ys, log0, y, e, d, rt, at, r, log);
            let xs = ys.push(x);
            assert(a0 + xs =~= b.push(x));
            assert(rx_acts(xs, at)) by {
                assert(seq![x][0] == x);
                assert forall|i: int| 0 <= i < ys.len() implies xs[i] == #[trigger] ys[i] by {}
            }
            assert(step_acts(log, log0.len() as int, r, xs)) by {
                assert(x is Tls || is_entry(log[n - 1], x));
                assert forall|i: int| 0 <= i < ys.len() implies xs[i] == #[trigger] ys[i] by {}
            }
            xs
        }
    }
}

/// How many acts there were when the datagram taken up at entry `t` was.
proof fn lemma_seen_at(h: Seq<Ev>, a0: Seq<Act>, ys: Seq<Act>, log0: Seq<TlsCall>, y: Seq<TlsCall>, t: nat, at: int) -> (s: int)
    requires
        log0.is_prefix_of(y),
        log0.len() <= t <= y.len(),
        norm(raw(h, a0)) == norm(log0),
        norm(raw(h, a0 + ys)) == norm(y),
        acts_in(h, a0 + ys),
        rx_acts(ys, at),
    ensures
        s == a0.len() + count(y.take(t as int)) - count(log0),
        a0.len() <= s <= a0.len() + ys.len(),
        count(raw(h, a0 + ys).take(s)) == count(y.take(t as int)),
{
    let x = raw(h, a0 + ys);
    let (lo, hi) = (a0.len() as int, x.len() as int);
    assert(x.take(lo) =~= raw(h, a0));
    assert(x.take(hi) =~= x);
    lemma_norm_len(x);
    lemma_norm_len(y);
    lemma_norm_len(raw(h, a0));
    lemma_norm_len(log0);
    lemma_norm_take(y, t as int);
    let z = y.take(t as int);
    assert(z.take(log0.len() as int) =~= log0);
    lemma_norm_take(z, log0.len() as int);
    lemma_all_kept(h, a0, ys, at);
    lemma_count_kept(x, lo, hi);
    let s = a0.len() + count(z) - count(log0);
    lemma_count_kept(x, lo, s);
    s
}

/// Every act of a step is an entry the logs keep.
proof fn lemma_all_kept(h: Seq<Ev>, a0: Seq<Act>, ys: Seq<Act>, at: int)
    requires
        acts_in(h, a0 + ys),
        rx_acts(ys, at),
    ensures
        forall|k: int| a0.len() <= k < a0.len() + ys.len() ==> kept(#[trigger] raw(h, a0 + ys)[k]),
{
    reveal(acts_in);
    let b = a0 + ys;
    assert forall|k: int| a0.len() <= k < b.len() implies kept(#[trigger] raw(h, b)[k]) by {
        assert(b[k] == ys[k - a0.len()]);
    }
}

/// Entries that are all kept count one each.
proof fn lemma_count_kept(x: Seq<TlsCall>, lo: int, s: int)
    requires
        0 <= lo <= s <= x.len(),
        forall|k: int| lo <= k < s ==> kept(#[trigger] x[k]),
    ensures
        count(x.take(s)) == count(x.take(lo)) + s - lo,
    decreases s,
{
    if lo < s {
        lemma_count_kept(x, lo, s - 1);
        assert(x.take(s).drop_last() =~= x.take(s - 1));
        assert(x.take(s).last() == x[s - 1]);
    }
}

proof fn lemma_in_push(h: Seq<Ev>, a0: Seq<Act>, ys: Seq<Act>, x: Act, at: int)
    requires
        acts_in(h, a0 + ys),
        rx_acts(ys, at),
        is_rx(x),
        x matches Act::Opened { at: b, seen, .. } ==> b == at && 0 <= at < h.len() && h[at] is Recv && a0.len() <= seen <= a0.len() + ys.len(),
        x matches Act::Refused { at: b, seen, code, .. } ==> b == at && 0 <= at < h.len() && h[at] is Recv && a0.len() <= seen <= a0.len()
            + ys.len() && code != KEY_UPDATE_ERROR,
        x matches Act::Tls { rand, .. } ==> 0 <= rand < h.len() && h[rand] is Rand,
    ensures
        acts_in(h, (a0 + ys).push(x)),
{
    reveal(acts_in);
    let (b, c) = (a0 + ys, (a0 + ys).push(x));
    assert forall|k: int| a0.len() <= k < b.len() implies !((#[trigger] c[k]) is Tick) && (c[k] matches Act::Opened { at: z, .. } ==> z == at) by {
        assert(c[k] == ys[k - a0.len()]);
    }
    assert forall|i: int| 0 <= i < c.len() implies match #[trigger] c[i] {
        Act::Opened { at, seen, .. } => since_ok(h, c, i, at, seen),
        Act::Refused { at, seen, code, .. } => since_ok(h, c, i, at, seen) && code != KEY_UPDATE_ERROR,
        Act::Tls { rand, .. } => 0 <= rand < h.len() && h[rand] is Rand,
        _ => true,
    } by {
        if i < b.len() {
            assert(b[i] == c[i]);
            match b[i] {
                Act::Opened { at, seen, .. } => {
                    assert(since_ok(h, b, i, at, seen));
                    assert forall|k: int| seen <= k < i implies !((#[trigger] c[k]) is Tick) && (c[k] matches Act::Opened { at: z, .. } ==> z == at) by {
                        assert(c[k] == b[k]);
                    }
                },
                Act::Refused { at, seen, .. } => {
                    assert(since_ok(h, b, i, at, seen));
                    assert forall|k: int| seen <= k < i implies !((#[trigger] c[k]) is Tick) && (c[k] matches Act::Opened { at: z, .. } ==> z == at) by {
                        assert(c[k] == b[k]);
                    }
                },
                _ => {},
            }
        }
    }
}

/// Life `l`, whose connection's log went from `log0` to `log` in a step given `h2[at]` or nothing, and the acts of the new entries.
#[verifier::spinoff_prover]
pub proof fn lemma_told_more(h: Seq<Ev>, h2: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, log0: Seq<TlsCall>, log: Seq<TlsCall>,
    d: Option<Seq<u8>>, rt: Seq<u8>, at: int, r: int) -> (xs: Seq<Act>)
    requires
        told_by(h, chains, l, log0),
        h.is_prefix_of(h2),
        acts_ok(chains, l.tp, log),
        log_by(log0, log, d, rt),
        d matches Some(x) ==> 0 <= at < h2.len() && h2[at] is Recv && ev_data(h2[at]) == x,
        drew_tls(h2, r, rt),
    ensures
        told_by(h2, chains, more(l, xs), log),
        rx_acts(xs, at),
        step_acts(log, log0.len() as int, r, xs),
        d is None ==> forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Tls,
        xs == log_acts(log, log0.len() as int, log.len() as int, at, r, l.acts.len()),
{
    lemma_told_idle(h, h2, chains, l, l, log0);
    reveal(told_by);
    lemma_all_seen(chains, l.tp, log);
    assert(log0.len() <= log.len()) by {
        reveal(log_by);
        reveal(log_ext);
    }
    let xs = lemma_grow(h2, l.acts, log0, log, d, rt, at, r, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
    assert(odcid_of(log) == odcid_of(log0)) by {
        reveal(log_by);
        reveal(log_ext);
        reveal(acts_ok);
    }
    xs
}

proof fn lemma_all_seen(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>)
    requires
        acts_ok(cfg, tp, log),
    ensures
        forall|i: int| 0 <= i < log.len() ==> ((#[trigger] log[i]) matches TlsCall::Got { seen, .. } ==> seen <= i),
        forall|i: int| 0 <= i < log.len() ==> ((#[trigger] log[i]) matches TlsCall::Bad { seen, .. } ==> seen <= i),
{
    assert forall|i: int| 0 <= i < log.len() implies ((#[trigger] log[i]) matches TlsCall::Got { seen, .. } ==> seen <= i) by {
        lemma_seen_le(cfg, tp, log, i);
    }
    assert forall|i: int| 0 <= i < log.len() implies ((#[trigger] log[i]) matches TlsCall::Bad { seen, .. } ==> seen <= i) by {
        lemma_seen_le(cfg, tp, log, i);
    }
}

/// The life of a connection the datagram `h[at]` opened, its first act the packet it was accepted for (`first_entry`).
#[verifier::spinoff_prover]
pub proof fn lemma_told_first(h: Seq<Ev>, chains: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, rt: Seq<u8>, at: int, r: int) -> (l: Life)
    requires
        acts_ok(chains, tp, log),
        0 <= at < h.len() && h[at] is Recv,
        born_by(log, ev_data(h[at]), rt),
        drew_tls(h, r, rt),
        quictls::cids::initial_od(ev_data(h[at])) matches Some(od) && od.len() >= 8,
    ensures
        told_by(h, chains, l, log),
        begins(h, l, l.acts[0]),
        l.tp == tp,
        l.out == Map::<u64, Seq<u8>>::empty(),
        l.ids == vstd::imap::IMap::<u64, (int, int)>::empty(),
        l.chals == vstd::imap::IMap::<(int, int), Addr>::empty(),
        rx_acts(l.acts, at),
        forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tls { rand, .. } ==> rand == r),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
        l.odcid == quictls::cids::initial_od(ev_data(h[at]))->0,
        l.acts == log_acts(log, 1, log.len() as int, at, r, 0),
{
    reveal(born_by);
    let d = ev_data(h[at]);
    let od = quictls::cids::initial_od(d)->0;
    let log0 = seq![TlsCall::Born { odcid: od }];
    assert(begun(log) && !(log[1] is Fed)) by {
        reveal(first_entry);
    }
    lemma_all_seen(chains, tp, log);
    assert(log0.len() <= log.len()) by {
        reveal(log_by);
        reveal(log_ext);
    }
    assert(norm(log0) == Seq::<TlsCall>::empty()) by {
        let e = Seq::<TlsCall>::empty();
        assert(log0 =~= e.push(log0[0]));
        lemma_norm_push(e, log0[0]);
    }
    let a0 = Seq::<Act>::empty();
    assert(acts_in(h, a0)) by { reveal(acts_in) }
    assert(norm(raw(h, a0)) == Seq::<TlsCall>::empty());
    let xs = lemma_grow(h, a0, log0, log, Some(d), rt, at, r, log.len() as int);
    assert(a0 + xs =~= xs);
    assert(log.take(log.len() as int) =~= log);
    let l = Life {
        odcid: od,
        tp,
        out: Map::empty(),
        ids: vstd::imap::IMap::empty(),
        chals: vstd::imap::IMap::empty(),
        acts: xs,
    };
    assert(log[0] == log0[0]) by {
        reveal(log_by);
        reveal(log_ext);
    }
    assert(told_by(h, chains, l, log)) by { reveal(told_by) }
    lemma_first_kept(h, xs, at, log, r);
    lemma_first_kind(chains, tp, log);
    lemma_od_named(d);
    assert(begins(h, l, l.acts[0])) by {
        reveal(first_entry);
    }
    l
}

/// The datagram that opens a connection names the ID its header has.
proof fn lemma_od_named(d: Seq<u8>)
    requires
        quictls::cids::initial_od(d) is Some,
    ensures
        dcid_of(d) == quictls::cids::initial_od(d),
{
}

/// Before TLS gave a secret there are Initial keys only.
proof fn lemma_only_initial(chains: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain,
    key: SpecKeyPair)
    requires
        may_take(chains, tp, a, d, off, gen, seen, p, key),
        a.len() == 1 && a[0] is Born,
    ensures
        p.kind is Initial,
{
    lemma_take_key(chains, tp, a, d, off, gen, seen, p, key);
    lemma_key_initial(a, p.kind, gen, key);
}

#[verifier::spinoff_prover]
proof fn lemma_take_key(chains: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain,
    key: SpecKeyPair)
    requires
        may_take(chains, tp, a, d, off, gen, seen, p, key),
    ensures
        key_is(a, p.kind, gen, key),
{
    reveal(may_take);
}

#[verifier::spinoff_prover]
proof fn lemma_key_initial(a: Seq<TlsCall>, k: quic::payload::PacketKind, gen: nat, key: SpecKeyPair)
    requires
        key_is(a, k, gen, key),
        a.len() == 1 && a[0] is Born,
    ensures
        k is Initial,
{
    hide(quictls::keys::rfc_initial_keys);
    hide(quictls::api_spec::qs_held::entry_keys);
    hide(quictls::api_spec::qs_gen::gen_keys);
    assert(forall|i: int, l: tls::flight::Level| !(#[trigger] quictls::api_spec::qs_held::installs(a, i, l)));
}

#[verifier::spinoff_prover]
proof fn lemma_first_kind(chains: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>)
    requires
        acts_ok(chains, tp, log),
        log.len() > 1,
    ensures
        log[1] matches TlsCall::Got { p, .. } ==> p.kind is Initial,
        log[1] matches TlsCall::Bad { p, .. } ==> p.kind is Initial,
{
    let a = log.take(1);
    assert(may_follow(chains, tp, a, log[1]) && a[0] is Born) by { reveal(acts_ok) }
    match log[1] {
        TlsCall::Got { d, off, gen, seen, p } => {
            assert(got_ok(chains, tp, a, d, off, gen, seen, p));
            lemma_got_first(chains, tp, a, d, off, gen, seen, p);
        },
        TlsCall::Bad { d, off, gen, seen, code, p } => {
            assert(bad_ok(chains, tp, a, d, off, gen, seen, code, p));
            lemma_bad_first(chains, tp, a, d, off, gen, seen, code, p);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_got_first(chains: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        got_ok(chains, tp, a, d, off, gen, seen, p),
        a.len() == 1 && a[0] is Born,
    ensures
        p.kind is Initial,
{
    reveal(got_ok);
    let key = choose|key: SpecKeyPair| #[trigger] may_take(chains, tp, a, d, off, gen, seen, p, key);
    lemma_only_initial(chains, tp, a, d, off, gen, seen, p, key);
}

#[verifier::spinoff_prover]
proof fn lemma_bad_first(chains: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, code: u64,
    p: SpecPlain)
    requires
        bad_ok(chains, tp, a, d, off, gen, seen, code, p),
        a.len() == 1 && a[0] is Born,
    ensures
        p.kind is Initial,
{
    reveal(bad_ok);
    let key = choose|key: SpecKeyPair| #[trigger] may_take(chains, tp, a, d, off, gen, seen, p, key);
    lemma_only_initial(chains, tp, a, d, off, gen, seen, p, key);
}

/// The first act is the first entry after the birth.
proof fn lemma_first_kept(h: Seq<Ev>, xs: Seq<Act>, at: int, log: Seq<TlsCall>, r: int)
    requires
        rx_acts(xs, at),
        norm(raw(h, xs)) == norm(log),
        begun(log),
        log[0] is Born,
        step_acts(log, 1, r, xs),
    ensures
        xs.len() > 0,
        xs[0] is Opened || xs[0] is Refused,
        is_entry(log[1], xs[0]),
{
    let x = raw(h, xs);
    lemma_norm_here(log, 1);
    assert(log.take(1).drop_last().len() == 0);
    assert(log.take(1).last() == log[0]);
    assert(count(log.take(1)) == 0) by {
        let e = Seq::<TlsCall>::empty();
        assert(log.take(1) =~= e.push(log[0]));
        lemma_norm_push(e, log[0]);
    }
    lemma_norm_len(log);
    lemma_norm_len(x);
    assert(x.len() > 0);
    let e = norm(log)[0];
    assert(e is Got || e is Bad);
    assert(is_rx(xs[0]));
    if xs[0] is Tls {
        assert(x[0] is Fed);
        lemma_norm_here(x, 0);
        assert(x.take(0).len() == 0);
        assert(norm(x)[0] is Fed);
    } else {
        assert(xs[0] is Opened || xs[0] is Refused);
        assert(x[0] == raw1(h, xs[0]));
        assert(named(log, 1, xs[0]));
        assert(kept(x[0]));
        lemma_norm_here(x, 0);
        assert(x.take(0) =~= Seq::empty());
        assert(count(x.take(0)) == 0);
        assert(norm(x)[0] == plain(x[0], seen_in(x.take(0), x[0])));
    }
}

// ---- the lives of a run ----------------------------------------------------------------------------------------------------

proof fn lemma_life_idle(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        life_told(h, cfg, l),
        h.is_prefix_of(h2),
        m.tp == l.tp,
        m.odcid == l.odcid,
        acts_idle(l.acts, m.acts),
    ensures
        life_told(h2, cfg, m),
{
    assert(l.acts.len() > 0) by { reveal(all_came) }
    lemma_came_on(h, h2, cfg, l, m);
    let log = choose|log: Seq<TlsCall>| #[trigger] told_by(h, cfg.chains, l, log);
    lemma_told_idle(h, h2, cfg.chains, l, m, log);
}

pub proof fn lemma_stash_kept(h: Seq<Ev>, h2: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, a: SpecSlot, b: SpecSlot)
    requires
        stash_told(h, o, j, a),
        h.is_prefix_of(h2),
        o.submap_of(o2),
        b.q.stash == a.q.stash || b.q.stash is None,
        addrs_grew(a.addrs, b.addrs),
    ensures
        stash_told(h2, o2, j, b),
{
    if b.q.stash is Some {
        let at = choose|at: int| #[trigger] kept_at(h, o, j, a, at);
        assert(kept_at(h, o, j, a, at));
        assert(o.dom().contains(at));
        assert(o2.dom().contains(at) && o2[at] == o[at]);
        assert(h2[at] == h[at]);
        assert(kept_at(h2, o2, j, b, at));
    }
}

/// Every life but `k` as it was, but for acts that received nothing; and so the connections that lead them.
pub open spec fn others_idle(old: SpecServer, new: SpecServer, w: World, w2: World, k: int) -> bool {
    &&& old.hist.is_prefix_of(new.hist) && new.cfg == old.cfg
    &&& w.owner.submap_of(w2.owner)
    &&& w.ls.len() <= w2.ls.len()
    &&& forall|j: int| 0 <= j < w2.ls.len() && j != k ==> j < w.ls.len() && (#[trigger] w2.ls[j]).tp == w.ls[j].tp && w2.ls[j].odcid
        == w.ls[j].odcid && acts_idle(w.ls[j].acts, w2.ls[j].acts)
    &&& forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] != k ==> 0 <= w2.who[c] < w2.ls.len() && w.who.contains_key(c)
        && w2.who[c] == w.who[c] && slot_same(old.slots[c], new.slots[c])
}

/// `heard_ok` after a unit, from what it says of life `k` alone (none, if `k` is no life).
#[verifier::spinoff_prover]
pub proof fn lemma_heard_but(old: SpecServer, new: SpecServer, w: World, w2: World, k: int)
    requires
        heard_ok(old, w),
        others_idle(old, new, w, w2, k),
        0 <= k < w2.ls.len() ==> life_told(new.hist, new.cfg, w2.ls[k]),
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == k ==> slot_told(new.hist, new.cfg, w2.ls[k], new.slots[c].q)
            && stash_told(new.hist, w2.owner, k, new.slots[c]),
    ensures
        heard_ok(new, w2),
{
    reveal(heard_ok);
    assert forall|j: int| 0 <= j < w2.ls.len() implies life_told(new.hist, new.cfg, #[trigger] w2.ls[j]) by {
        if j != k {
            assert(w2.ls[j].tp == w.ls[j].tp && j < w.ls.len());
            assert(life_told(old.hist, old.cfg, w.ls[j]));
            lemma_life_idle(old.hist, new.hist, old.cfg, w.ls[j], w2.ls[j]);
        }
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies slot_told(new.hist, new.cfg, w2.ls[w2.who[c]], new.slots[c].q)
        && stash_told(new.hist, w2.owner, w2.who[c], new.slots[c]) by {
        let j = w2.who[c];
        if j != k {
            assert(w.who.contains_key(c));
            let (a, b) = (old.slots[c].q, new.slots[c].q);
            let (l, m) = (w.ls[j], w2.ls[j]);
            lemma_told_idle(old.hist, new.hist, old.cfg.chains, l, m, a.log);
            lemma_stash_kept(old.hist, new.hist, w.owner, w2.owner, j, old.slots[c], new.slots[c]);
        }
    }
}

/// The acts a unit adds to the life of slot `c`, whose connection took the entries of a step given the datagram `d`, `h[at]`.
#[verifier::spinoff_prover]
pub proof fn lemma_heard_acts(old: SpecServer, new: SpecServer, w: World, c: ConnId, d: Option<Seq<u8>>, rt: Seq<u8>, at: int, r: int) -> (xs: Seq<
    Act,
>)
    requires
        heard_ok(old, w),
        w.who.contains_key(c),
        old.hist.is_prefix_of(new.hist),
        new.cfg == old.cfg,
        rx_stepped(old.slots[c].q, new.slots[c].q, d, rt),
        d matches Some(x) ==> 0 <= at < new.hist.len() && new.hist[at] is Recv && ev_data(new.hist[at]) == x,
        drew_tls(new.hist, r, rt),
        at >= old.hist.len() || late(old.slots[c].q.tls.cfg, old.slots[c].q.tls.tp, old.slots[c].q.log, new.slots[c].q.log),
    ensures
        slot_told(new.hist, new.cfg, more(w.ls[w.who[c]], xs), new.slots[c].q),
        rx_acts(xs, at),
        d is None ==> forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Tls,
        step_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, r, xs),
        forall|i: int| 0 <= i < xs.len() ==> taken_now(old.hist, old.cfg, w.ls[w.who[c]], at, #[trigger] xs[i]),
        xs == heard_more(w.ls[w.who[c]], old.slots[c].q.log, new.slots[c].q.log, at, r),
{
    reveal(heard_ok);
    let l = w.ls[w.who[c]];
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    let xs = lemma_told_more(old.hist, new.hist, old.cfg.chains, l, a.log, b.log, d, rt, at, r);
    if at < old.hist.len() {
        lemma_late_acts(old.hist, old.cfg, l, a.log, b.log, xs, at, r);
    }
    xs
}

/// The packets of a pump are held back.
#[verifier::spinoff_prover]
proof fn lemma_late_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<TlsCall>, b: Seq<TlsCall>, xs: Seq<Act>, at: int, r: int)
    requires
        told_by(h, cfg.chains, l, a),
        late(cfg.chains, l.tp, a, b),
        step_acts(b, a.len() as int, r, xs),
        rx_acts(xs, at),
    ensures
        forall|i: int| 0 <= i < xs.len() ==> taken_now(h, cfg, l, at, #[trigger] xs[i]),
{
    assert forall|i: int| 0 <= i < xs.len() implies taken_now(h, cfg, l, at, #[trigger] xs[i]) by {
        if !(xs[i] is Tls) {
            let k = choose|k: int| a.len() <= k < b.len() && is_entry(#[trigger] b[k], xs[i]);
            reveal(late);
            assert(b[k] is Got || b[k] is Bad);
            crate::came::lemma_undone_before(h, cfg, l, a);
        }
    }
}

/// A step that may take packets or call TLS: what `receive_step` and `pump_step` say of the log.
pub open spec fn rx_stepped(a: SpecQuicServer, b: SpecQuicServer, d: Option<Seq<u8>>, rt: Seq<u8>) -> bool {
    &&& b.tls.cfg == a.tls.cfg && b.tls.tp == a.tls.tp
    &&& acts_ok(b.tls.cfg, b.tls.tp, b.log)
    &&& ran_ok(b.log, b.tls)
    &&& log_by(a.log, b.log, d, rt)
}

/// `heard_ok` of lives that differ in what they wrote and drew alone.
pub proof fn lemma_heard_filled(s: SpecServer, w: World, f: World)
    requires
        world_ok(s, w),
        heard_ok(s, w),
        f.who == w.who,
        f.owner == w.owner,
        f.ls.len() == w.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w.ls[j].acts && f.ls[j].tp == w.ls[j].tp && f.ls[j].odcid == w.ls[j].odcid,
    ensures
        heard_ok(s, f),
{
    assert(s.hist =~= s.hist.take(s.hist.len() as int));
    assert forall|j: int| 0 <= j < f.ls.len() implies acts_idle(w.ls[j].acts, (#[trigger] f.ls[j]).acts) by {
        assert(w.ls[j].acts =~= f.ls[j].acts.take(w.ls[j].acts.len() as int));
    }
    lemma_heard_but(s, s, w, f, -1);
}

// ---- the connection's steps -------------------------------------------------------------------------------------------------

proof fn lemma_run_kept(t: SpecTls, fs: Seq<SpecTlsFeed>)
    ensures
        tls_run(t, fs).cfg == t.cfg,
        tls_run(t, fs).tp == t.tp,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_run_kept(t, fs.drop_last());
    }
}

proof fn lemma_fed_kept(a: SpecTls, b: SpecTls, rt: Seq<u8>)
    requires
        tls_fed_by(a, b, rt),
    ensures
        b.cfg == a.cfg,
        b.tp == a.tp,
{
    reveal(tls_fed_by);
    let fs = choose|fs: Seq<SpecTlsFeed>| #[trigger] tls_run(a, fs) == b;
    lemma_run_kept(a, fs);
}

pub proof fn lemma_receive_rx(a: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, b: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(a, d, path, now, r, b, ev),
    ensures
        rx_stepped(a, b, Some(d), r.tls),
        b.stash is None || b.stash == a.stash || b.stash == Some((d, path)) && conn_paths(b.v_conn_spec()).contains(path),
{
    quictls::qsg::feds::lemma_stash_path(a, d, path, now, r, b, ev);
    reveal(receive_step);
    lemma_fed_kept(a.tls, b.tls, r.tls);
}

pub proof fn lemma_pump_rx(a: SpecQuicServer, now: u64, r: SpecRand, b: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(a, now, r, b, ev, prog),
    ensures
        rx_stepped(a, b, stashed(a), r.tls),
        late(a.tls.cfg, a.tls.tp, a.log, b.log),
        b.stash == a.stash || b.stash is None,
{
    reveal(pump_step);
    lemma_fed_kept(a.tls, b.tls, r.tls);
}

/// What `accept` says of the log, and that TLS sends some transport parameters.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_rx(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        acts_ok(q.tls.cfg, q.tls.tp, q.log),
        ran_ok(q.log, q.tls),
        born_by(q.log, d, r.tls),
        q.stash is None,
        q.tls.tp.len() > 0,
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: quic::api_spec::conn_view::SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] quictls::api_spec::qs_kp::accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    quictls::api_spec::qs_step::lemma_accept_tls(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_accept_stash(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_tp_some(c.hs.local_tp@);
}

/// A connection just accepted keeps no datagram.
proof fn lemma_accept_stash(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<quic::aead::SpecKeyPair>>, c: quic::api_spec::conn_view::SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        quictls::api_spec::qs_kp::accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        q.stash is None,
{
    reveal(quictls::api_spec::qs_kp::accept_mid_kp);
}

proof fn lemma_tp_some(p: quic::tp::SpecTp)
    ensures
        quic::tp::spec_server_tp_bytes(p).len() > 0,
{
    assert forall|id: u64, v: Seq<u8>| (#[trigger] quic::tp::spec_tp_entry(id, v)).len() > 0 by {
        wire::varint::lemma_varint_nonempty(id);
    }
}

pub proof fn lemma_timeout_rx(a: SpecQuicServer, now: u64, rand: Seq<u8>, b: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(a, now, rand, b, ev),
    ensures
        rx_same(a, b),
{
    reveal(timeout_step);
}

pub proof fn lemma_transmit_rx(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, b, p, out),
    ensures
        rx_same(a, b),
{
    reveal(transmit_step);
    let m = choose|m: SpecQuicServer| #[trigger]
        quictls::api_spec::qs_kp::qs_aead_close(quictls::api_spec::qs_kp::qs_updated(a, now, p is Some), m, now)
            && quictls::api_spec::qs_kp::qs_tx_kp(m, now, b, p, out);
    reveal(quictls::api_spec::qs_kp::qs_tx_kp);
}

pub proof fn lemma_reset_rx(a: SpecQuicServer, tail: Seq<u8>, now: u64, b: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        quictls::api::qs_reset_step(a, tail, now, b, ev),
    ensures
        rx_same(a, b),
{
    reveal(quictls::api::qs_reset_step);
}

/// The shell's own calls.
pub proof fn lemma_call_rx(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        rx_same(a, b),
{
    if shell_answered(a, b) {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        reveal(respond_step);
    }
}

/// The random bytes TLS takes are not among the connection IDs a pool redraws, so they are the draw's own.
#[verifier::spinoff_prover]
pub proof fn lemma_drew_tls(h: Seq<Ev>, u: Unit, at: (int, int), rnd: SpecRand)
    requires
        drew_at(h, u, at),
        u is Datagram && u->Datagram_rnd == rnd || u is Pump && u->Pump_rnd == rnd,
    ensures
        drew_tls(h, at.0, rnd.tls),
{
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>|
        half_at(h, at.0, false, p) && #[trigger] drawn_pool(p2, p) && rnd == crate::io::rand_of(p2);
    let o = 3 * quic::conn::RAND_LEN as int;
    assert forall|i: int| o <= i < p.len() implies p2[i] == p[i] by {
        assert(!in_ranges(i));
    }
    assert(crate::io::rand_of(p2).tls =~= crate::io::rand_of(p).tls);
}

/// Every life is as the RFC allows.
pub proof fn lemma_lives_heard(s: SpecServer, w: World)
    requires
        heard_ok(s, w),
    ensures
        forall|j: int| 0 <= j < w.ls.len() ==> all_came(s.hist, s.cfg, #[trigger] w.ls[j]),
        forall|j: int| 0 <= j < w.ls.len() ==> acts_heard(s.hist, s.cfg, #[trigger] w.ls[j]),
{
    reveal(heard_ok);
    assert forall|j: int| 0 <= j < w.ls.len() implies all_came(s.hist, s.cfg, #[trigger] w.ls[j]) by {
        assert(life_told(s.hist, s.cfg, w.ls[j]));
    }
    assert forall|j: int| 0 <= j < w.ls.len() implies acts_heard(s.hist, s.cfg, #[trigger] w.ls[j]) by {
        assert(life_told(s.hist, s.cfg, w.ls[j]));
        let log = choose|log: Seq<TlsCall>| #[trigger] told_by(s.hist, s.cfg.chains, w.ls[j], log);
        lemma_acts_heard(s.hist, s.cfg, w.ls[j], log);
    }
}

} // verus!
