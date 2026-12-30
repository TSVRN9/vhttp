//! How long the statement waits for a challenge's answer against how long the server does (row mm-rec-paths, a path's
//! failure): at a view where the server's active path is the acts' current one and its round trips are told, the two are one.

#[allow(unused_imports)]
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::gone_paths::rtt_as;
#[allow(unused_imports)]
use crate::theorem::Addr;
#[allow(unused_imports)]
use crate::theorem::SpecConfig;
#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::Ev;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::api_spec::conn_paths::conn_chal_pto;
#[allow(unused_imports)]
use quic::api_spec::evict::path_slot;
#[allow(unused_imports)]
use quic::api_spec::path_heard::tr;
#[allow(unused_imports)]
use quic::amp::AmpEv;
#[allow(unused_imports)]
use quic::path::Paths;
#[allow(unused_imports)]
use quic::datagram::PathId;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# A value of
//# three times the larger of the current PTO or the PTO for the new path
//# (using kInitialRtt, as defined in [QUIC-RECOVERY]) is RECOMMENDED.
/// The wait that `master::waits_until` gives a challenge sent at `t` to the address of path `q` is three of the PTO the
/// connection times it with (`conn_chal_pto`), where the connection's active path is to the acts' `current_path`.
pub proof fn lemma_chal_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecConn, m: Map<PathId, Addr>, q: PathId, t: u64)
    requires
        quic::conn::conn_ld_ok(s),
        rtt_as(h, cfg, l, a, s.ld.now_state(), m),
        m.contains_key(q),
        m.contains_key(s.paths.paths.active_spec()),
        m[s.paths.paths.active_spec()] == current_path(h, cfg, l, a),
        s.v_peer_mad_spec() == their_mad(tls(h, cfg, l, a).1),
    ensures
        waits_until(h, cfg, l, a, t, m[q]) == t + 3 * conn_chal_pto(s, q),
{
    let p = s.paths.paths.active_spec();
    assert(s.rs->0 == s.ld.now_state().v) by {
        reveal(quic::conn::conn_ld_ok);
    }
    assert(s.ld.now_state().v.rtt[path_slot(q)] == rtt(h, cfg, l, a, m[q]));
    assert(s.ld.now_state().v.rtt[path_slot(p)] == rtt(h, cfg, l, a, m[p]));
}

/// Each challenge a path's history has as sent went in an act whose wait for the answer ends at the deadline the history
/// gives it: `Asked`'s clock and three of its PTO.
pub open spec fn chal_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Paths, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId, s: int|
        ps.ever(q) && 0 <= s < tr(ps, q).len() && (#[trigger] tr(ps, q)[s]) is Asked ==> m.contains_key(q) && exists|n: int|
            #[trigger] asks_at(h, a, n, tr(ps, q)[s]->Asked_data@, m[q]) && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), m[q])
                == tr(ps, q)[s]->Asked_now + 3 * tr(ps, q)[s]->Asked_pto_us
}

/// It holds on while no history gains a challenge and the acts only grow.
pub proof fn lemma_chal_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, ps: Paths, ps2: Paths, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        chal_told(h, cfg, l, a, ps, m),
        a.is_prefix_of(b),
        forall|q: PathId, s: int|
            ps2.ever(q) && 0 <= s < tr(ps2, q).len() && (#[trigger] tr(ps2, q)[s]) is Asked ==> ps.ever(q) && s < tr(ps, q).len()
                && tr(ps, q)[s] == tr(ps2, q)[s],
        forall|q: PathId| #[trigger] m.contains_key(q) && ps2.ever(q) ==> m2.contains_key(q) && m2[q] == m[q],
    ensures
        chal_told(h, cfg, l, b, ps2, m2),
{
    assert forall|q: PathId, s: int| ps2.ever(q) && 0 <= s < tr(ps2, q).len() && (#[trigger] tr(ps2, q)[s]) is Asked implies m2.contains_key(q)
        && exists|n: int| #[trigger] asks_at(h, b, n, tr(ps2, q)[s]->Asked_data@, m2[q]) && waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), m2[q])
            == tr(ps2, q)[s]->Asked_now + 3 * tr(ps2, q)[s]->Asked_pto_us by {
        assert(tr(ps, q)[s] == tr(ps2, q)[s]);
        let n = choose|n: int| #[trigger] asks_at(h, a, n, tr(ps, q)[s]->Asked_data@, m[q]) && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), m[q])
            == tr(ps, q)[s]->Asked_now + 3 * tr(ps, q)[s]->Asked_pto_us;
        assert(b[n] == a[n] && b.take(n) =~= a.take(n));
        assert(asks_at(h, b, n, tr(ps2, q)[s]->Asked_data@, m2[q]));
    }
}

/// The act that sends a challenge gives it that wait: at the view it is sent from, `s`, the active path is to `current_path`
/// and the round trips are told, and the history's entry has the act's clock and the connection's PTO.
pub proof fn lemma_chal_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, s: SpecConn, m: Map<PathId, Addr>, q: PathId, d: Seq<u8>, t: u64, pto: u64)
    requires
        quic::conn::conn_ld_ok(s),
        rtt_as(h, cfg, l, a, s.ld.now_state(), m),
        m.contains_key(q),
        m.contains_key(s.paths.paths.active_spec()),
        m[s.paths.paths.active_spec()] == current_path(h, cfg, l, a),
        s.v_peer_mad_spec() == their_mad(tls(h, cfg, l, a).1),
        asks_at(h, a.push(x), a.len() as int, d, m[q]),
        t == ev_now(h[x->Sent_at]),
        pto == conn_chal_pto(s, q),
    ensures
        exists|n: int| #[trigger] asks_at(h, a.push(x), n, d, m[q]) && waits_until(h, cfg, l, a.push(x).take(n), ev_now(h[a.push(x)[n]->Sent_at]), m[q])
            == t + 3 * pto,
{
    let b = a.push(x);
    assert(b.take(a.len() as int) =~= a);
    assert(b[a.len() as int] == x);
    lemma_chal_wait(h, cfg, l, a, s, m, q, t);
}

} // verus!
