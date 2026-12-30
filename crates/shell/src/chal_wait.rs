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

} // verus!
