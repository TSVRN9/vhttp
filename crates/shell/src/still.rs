//! The acts of a connection that is over (`still`): it takes nothing in, reads nothing and sends no more than closes. So its handshake stays as it was,
//! and what had to close it has to close it still (`lemma_must_still`); and the acts done by a clock read say so by the history until then
//! (`lemma_must_then`). Used for the connections that are over and show no end (`shut_silent`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::heard::is_rx;
use crate::master::*;
use crate::theorem::*;
use h3::api_spec::h3_refused::rfc_h3_close;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::tp::rfc_transport_params;
use tls::flight::Level;
use tls::server::spec_on_crypto;

verus! {

/// Act `x` takes nothing in, reads nothing, and sends no more than closes.
pub open spec fn still_act(x: Act) -> bool {
    !is_rx(x) && !(x is Read) && (x matches Act::Sent { ps, .. } ==> only_closes(ps))
}

/// So is every act of `a` from the `n`th on.
pub open spec fn still(a: Seq<Act>, n: int) -> bool {
    0 <= n <= a.len() && forall|i: int| n <= i < a.len() ==> still_act(#[trigger] a[i])
}

/// Act `x` is of the first `n` events.
pub open spec fn within(x: Act, n: int) -> bool {
    match x {
        Act::Tick { at } | Act::Opened { at, .. } | Act::Refused { at, .. } | Act::Reset { at } | Act::Sent { at, .. } => 0 <= at < n,
        Act::Tls { rand, .. } => 0 <= rand < n,
        _ => true,
    }
}

pub open spec fn all_within(a: Seq<Act>, n: int) -> bool {
    forall|i: int| 0 <= i < a.len() ==> within(#[trigger] a[i], n)
}

// =====================================================================================================================
// Nothing more is taken in
// =====================================================================================================================

/// Packets with closes alone, and no close, have no frame.
proof fn lemma_no_frames(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        only_closes(ps),
        last_close(frames_of(0, arbitrary(), ps)) is None,
    ensures
        frames_of(now, to, ps) == Seq::<Fr>::empty(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let (q, p) = (ps.drop_last(), ps.last());
        let f = frs(p.kind, p.pn, 0, arbitrary(), p.frames);
        let g = frames_of(0, arbitrary(), q);
        if p.frames.len() > 0 {
            let z = p.frames.len() - 1;
            assert(ps[ps.len() - 1].frames[z] is ConnectionClose);
            assert((g + f).last() == f[z]);
            assert(false);
        }
        assert(f =~= Seq::<Fr>::empty());
        assert(g + f =~= g);
        assert(only_closes(q)) by {
            assert forall|m: int, x: int| 0 <= m < q.len() && 0 <= x < q[m].frames.len() implies #[trigger] q[m].frames[x] is ConnectionClose by {
                assert(ps[m].frames[x] is ConnectionClose);
            }
        }
        lemma_no_frames(now, to, q);
        assert(frames_of(now, to, ps) =~= Seq::<Fr>::empty());
    }
}

/// The acts `a` by the history `h` and `b` by `g` say the same of all that may have to close the connection, but for single packets.
#[verifier::opaque]
pub open spec fn says_same(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& frames_in(g, b) == frames_in(h, a)
    &&& frames_out(g, b) == frames_out(h, a)
    &&& tls(g, cfg, l, b) == tls(h, cfg, l, a)
    &&& first_scid(b) == first_scid(a)
    &&& h3_seen(g, l, b) == h3_seen(h, l, a)
    &&& forall|lv: Level| #[trigger] tls_fed(b, lv) == tls_fed(a, lv)
    &&& forall|id: u64| #[trigger] h3_read(b, id) == h3_read(a, id)
    &&& forall|id: u64| #[trigger] request_ends(g, l, b, id) == request_ends(h, l, a, id)
}

/// Nothing HTTP/3 read, and no frame that closes a critical stream, has to close it.
pub open spec fn app_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    critical_ends(h, a) || uni_ends(h, l, a) || req_ends(h, l, a) || exists|c: u64| #[trigger] app_ends(h, cfg, l, a, c)
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_app_same(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        says_same(h, g, cfg, l, a, b),
        app_must(h, cfg, l, a),
    ensures
        app_must(g, cfg, l, b),
{
    reveal(says_same);
    if critical_ends(h, a) {
        assert forall|id: u64| #[trigger] read_bytes(h, a, id) == read_bytes(g, b, id) by {
            assert(h3_read(b, id) == h3_read(a, id));
        }
        assert(critical_ends(g, b));
    } else {
        let (id, c) = choose|id: u64, c: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c) && (id % 4 == 0
            ==> request_ends(h, l, a, id));
        assert(h3_read(b, id) == h3_read(a, id));
        assert(request_ends(g, l, b, id) == request_ends(h, l, a, id));
        assert(rfc_h3_close(h3_seen(g, l, b), id, h3_read(b, id).1, c));
        assert(app_ends(g, cfg, l, b, c));
    }
}

/// The handshake, or what the client's transport parameters are, has to close it.
pub open spec fn hs_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let (_, ev, stop) = tls(h, cfg, l, a);
    stop is Some || left_behind(h, cfg, l, a) || (peer_params(ev) matches Some(b) && match rfc_transport_params(b, true) {
        Err(_) => true,
        Ok(t) => t.initial_source_connection_id != Some(first_scid(a)),
    })
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_hs_same(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        says_same(h, g, cfg, l, a, b),
        hs_must(h, cfg, l, a),
    ensures
        hs_must(g, cfg, l, b),
{
    reveal(says_same);
    assert(tls_fed(b, Level::Initial) == tls_fed(a, Level::Initial));
    assert(tls_fed(b, Level::Handshake) == tls_fed(a, Level::Handshake));
}

/// A packet has to: one refused, or one with a frame that breaks a rule.
pub open spec fn packet_must(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    (exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused) || exists|n: int| #[trigger] act_ends(h, cfg, a, n)
}

/// `must_close` is these three.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_must_split(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        must_close(h, cfg, l, a),
    ensures
        packet_must(h, cfg, a) || app_must(h, cfg, l, a) || hs_must(h, cfg, l, a),
{
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_must_join(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        packet_must(h, cfg, a) || app_must(h, cfg, l, a) || hs_must(h, cfg, l, a),
    ensures
        must_close(h, cfg, l, a),
{
}

/// What the acts `a` and `a` with one more, that is still, say alike.
pub open spec fn folds_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& frames_in(h, b) == frames_in(h, a)
    &&& frames_out(h, b) == frames_out(h, a)
    &&& tls(h, cfg, l, b) == tls(h, cfg, l, a)
    &&& read_ids(b) == read_ids(a)
    &&& forall|id: u64| #[trigger] h3_read(b, id) == h3_read(a, id)
    &&& forall|lv: Level| #[trigger] tls_fed(b, lv) == tls_fed(a, lv)
    &&& a.len() > 0 && first_scid(b) == first_scid(a)
}

pub(crate) proof fn lemma_folds_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        a.len() > 0,
        still_act(x),
        closed_by_us(h, a.push(x)) is None,
    ensures
        folds_same(h, cfg, l, a, a.push(x)),
        closed_by_us(h, a) is None,
{
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    assert(b.last() == x);
    if let Act::Sent { at, ps, .. } = x {
        lemma_no_frames(ev_now(h[at]), ev_peer(h[at]), ps);
    }
    assert(frames_in(h, a) + Seq::<Fr>::empty() =~= frames_in(h, a));
    assert(frames_out(h, a) + Seq::<Fr>::empty() =~= frames_out(h, a));
    assert(b[0] == a[0]);
}

/// What HTTP/3 needed of a stream, too.
pub(crate) proof fn lemma_reads_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        still_act(x),
        folds_same(h, cfg, l, a, a.push(x)),
    ensures
        h3_seen(h, l, a.push(x)) == h3_seen(h, l, a),
        forall|id: u64| #[trigger] read_bytes(h, a.push(x), id) == read_bytes(h, a, id),
        forall|id: u64| #[trigger] request_ends(h, l, a.push(x), id) == request_ends(h, l, a, id),
{
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    assert forall|id: u64| #[trigger] read_bytes(h, b, id) == read_bytes(h, a, id) by {
        assert(h3_read(b, id) == h3_read(a, id));
    }
    let (s, t) = (h3_seen(h, l, b), h3_seen(h, l, a));
    assert(s.req =~= t.req);
    assert(s.uni =~= t.uni);
    assert forall|id: u64| #[trigger] request_ends(h, l, b, id) == request_ends(h, l, a, id) by {
        assert(heeded(h, l, b, id) == heeded(h, l, a, id));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_must_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        a.len() > 0,
        still_act(x),
        closed_by_us(h, a.push(x)) is None,
        must_close(h, cfg, l, a),
    ensures
        must_close(h, cfg, l, a.push(x)),
        closed_by_us(h, a) is None,
{
    let b = a.push(x);
    lemma_folds_still(h, cfg, l, a, x);
    lemma_reads_still(h, cfg, l, a, x);
    lemma_must_split(h, cfg, l, a);
    if packet_must(h, cfg, a) {
        lemma_packet_one(h, cfg, a, x);
    } else {
        assert(says_same(h, h, cfg, l, a, b)) by {
            reveal(says_same);
        }
        if app_must(h, cfg, l, a) {
            lemma_app_same(h, h, cfg, l, a, b);
        } else {
            lemma_hs_same(h, h, cfg, l, a, b);
        }
    }
    lemma_must_join(h, cfg, l, b);
}

proof fn lemma_packet_one(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, x: Act)
    requires
        packet_must(h, cfg, a),
    ensures
        packet_must(h, cfg, a.push(x)),
{
    let b = a.push(x);
    if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused;
        assert(b[i] is Refused);
    } else {
        let n = choose|n: int| #[trigger] act_ends(h, cfg, a, n);
        assert(b.take(n) =~= a.take(n) && b.take(n + 1) =~= a.take(n + 1) && b[n] == a[n] && b[0] == a[0]);
        assert(act_ends(h, cfg, b, n));
    }
}

/// What had to close a connection has to still, with no close sent.
pub proof fn lemma_must_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        still(a, n),
        0 < n,
        closed_by_us(h, a) is None,
        must_close(h, cfg, l, a.take(n)),
    ensures
        must_close(h, cfg, l, a),
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let (b, x) = (a.drop_last(), a.last());
        assert(b.push(x) =~= a);
        assert(b.take(n) =~= a.take(n));
        assert(closed_by_us(h, b) is None);
        assert forall|i: int| n <= i < b.len() implies still_act(#[trigger] b[i]) by {
            assert(a[i] == b[i]);
        }
        lemma_must_still(h, cfg, l, b, n);
        assert(still_act(a[a.len() - 1]));
        lemma_must_one(h, cfg, l, b, x);
    }
}

/// The handshake stays as it was.
pub proof fn lemma_tls_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        still(a, n),
    ensures
        tls(h, cfg, l, a) == tls(h, cfg, l, a.take(n)),
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(n) =~= a.take(n));
        assert forall|i: int| n <= i < b.len() implies still_act(#[trigger] b[i]) by {
            assert(a[i] == b[i]);
        }
        lemma_tls_still(h, cfg, l, b, n);
        assert(still_act(a[a.len() - 1]));
    }
}

// =====================================================================================================================
// The history until then
// =====================================================================================================================

/// The handshake is by either history the same.
#[verifier::spinoff_prover]
proof fn lemma_tls_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
    ensures
        tls(g, cfg, l, a) == tls(h, cfg, l, a),
{
    assert(g.is_prefix_of(h));
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Tls { rand, .. } ==> 0 <= rand < g.len()) by {
        assert(within(a[i], g.len() as int));
    }
    crate::came::lemma_tls_same(g, h, cfg, l, l, a);
}

/// The acts are of the history `g`, the first events of `h`: what they say is the same by either.
pub proof fn lemma_folds_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
    ensures
        time_of(g, a) == time_of(h, a),
        frames_in(g, a) == frames_in(h, a),
        frames_out(g, a) == frames_out(h, a),
        tls(g, cfg, l, a) == tls(h, cfg, l, a),
    decreases a.len(),
{
    lemma_tls_then(h, g, cfg, l, a);
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], g.len() as int) by {
            assert(a[i] == b[i]);
        }
        lemma_folds_then(h, g, cfg, l, b);
        assert(within(a[a.len() - 1], g.len() as int));
        match a.last() {
            Act::Tick { at } | Act::Opened { at, .. } | Act::Refused { at, .. } | Act::Reset { at } | Act::Sent { at, .. } => {
                assert(g[at] == h[at]);
            },
            _ => {},
        }
    }
}

proof fn lemma_take_within(a: Seq<Act>, n: int, k: int)
    requires
        all_within(a, n),
        0 <= k <= a.len(),
    ensures
        all_within(a.take(k), n),
{
    assert forall|i: int| 0 <= i < k implies within(#[trigger] a.take(k)[i], n) by {
        assert(a.take(k)[i] == a[i]);
    }
}

/// The server was asked to stop by the clock read `t`, of `g`.
proof fn lemma_stop_then(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
    ensures
        last_tick(a) matches Some(t) ==> t < g.len() && stopped(g, t) == stopped(h, t),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_take_within(a, g.len() as int, a.len() - 1);
        assert(b =~= a.take(a.len() - 1));
        lemma_stop_then(h, g, b);
        assert(within(a[a.len() - 1], g.len() as int));
        if let Act::Tick { at } = a.last() {
            if stopped(h, at) {
                let i = choose|i: int| 0 <= i < at && i < h.len() && #[trigger] h[i] is Stop;
                assert(g[i] is Stop);
            }
            if stopped(g, at) {
                let i = choose|i: int| 0 <= i < at && i < g.len() && #[trigger] g[i] is Stop;
                assert(h[i] is Stop);
            }
        }
    }
}

pub(crate) proof fn lemma_heeded_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
    ensures
        heeded(g, l, a, id) == heeded(h, l, a, id),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_take_within(a, g.len() as int, a.len() - 1);
        assert(b =~= a.take(a.len() - 1));
        lemma_heeded_then(h, g, cfg, l, b, id);
        lemma_folds_then(h, g, cfg, l, b);
        assert forall|n: int| 0 <= n <= b.len() implies (last_tick(#[trigger] b.take(n)) matches Some(t) ==> stopped(g, t) == stopped(h, t)) by {
            lemma_take_within(b, g.len() as int, n);
            lemma_stop_then(h, g, b.take(n));
        }
        assert(unneeded(g, l, b, id) == unneeded(h, l, b, id));
    }
}

/// What must close the connection by `h` must by `g`.
#[verifier::spinoff_prover]
pub proof fn lemma_must_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        must_close(h, cfg, l, a),
    ensures
        must_close(g, cfg, l, a),
{
    lemma_must_split(h, cfg, l, a);
    if packet_must(h, cfg, a) {
        lemma_packet_then(h, g, cfg, l, a);
    } else {
        lemma_folds_then(h, g, cfg, l, a);
        assert(says_same(h, g, cfg, l, a, a)) by {
            reveal(says_same);
            assert forall|id: u64| #[trigger] request_ends(g, l, a, id) == request_ends(h, l, a, id) by {
                lemma_heeded_then(h, g, cfg, l, a, id);
            }
            let (s, t) = (h3_seen(g, l, a), h3_seen(h, l, a));
            assert(s.req =~= t.req);
            assert(s.uni =~= t.uni);
        }
        if app_must(h, cfg, l, a) {
            lemma_app_same(h, g, cfg, l, a, a);
        } else {
            lemma_hs_same(h, g, cfg, l, a, a);
        }
    }
    lemma_must_join(g, cfg, l, a);
}

#[verifier::spinoff_prover]
proof fn lemma_packet_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        packet_must(h, cfg, a),
    ensures
        packet_must(g, cfg, a),
{
    if exists|n: int| #[trigger] act_ends(h, cfg, a, n) {
        let n = choose|n: int| #[trigger] act_ends(h, cfg, a, n);
        lemma_take_within(a, g.len() as int, n);
        lemma_take_within(a, g.len() as int, n + 1);
        lemma_folds_then(h, g, cfg, l, a.take(n));
        lemma_folds_then(h, g, cfg, l, a.take(n + 1));
        assert(act_ends(g, cfg, a, n));
    }
}

} // verus!
