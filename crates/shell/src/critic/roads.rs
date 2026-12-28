//! What `roads::roads_told` refuses (`story::accounted_by` has it): a server that keeps sending to the address its client left, though it has
//! a path to the new one that it can send on; and one that cannot go there and does not say in the life where it stayed.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::pathed::*;
use crate::roads::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::conn_paths::{has_dcid, reaches};
use quic::datagram::PathId;
use quic::route::ConnId;

verus! {

/// Unit `k` put a packet into slot `c`'s life, the first `m` acts' last, that moves a connection; slot `c` stayed, and is open.
pub open spec fn moving(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, m: int) -> bool {
    let j = led_of(run, units, k).0.who[c];
    let (b, a) = (whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j]);
    &&& 0 <= k < units.len()
    &&& run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c) && run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& b.len() < m <= a.len() && follows(a.take(m))
}

/// The act that opened it.
pub open spec fn mover(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, m: int) -> Act {
    whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]][m - 1]
}

/// It stayed at another address, with path `p` to the new one there to send on, or with `p` there and a client whose connection ID is
/// zero-length, so that no ID was missing (the server before docs/rca/2026-12-27-moved-client-without-a-cid.md).
pub proof fn lemma_left_behind_rejects(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, m: int, p: PathId)
    requires
        moving(run, units, k, c, m),
        road(run[k + 1], c) != ev_peer(run[k + 1].hist[mover(run, units, k, c, m)->Opened_at]),
        run[k + 1].slots[c].addrs.contains_key(p),
        run[k + 1].slots[c].addrs[p] == ev_peer(run[k + 1].hist[mover(run, units, k, c, m)->Opened_at]),
        reaches(run[k + 1].slots[c].q.h3s.conn.paths.paths, p) || run[k + 1].slots[c].q.h3s.conn.cids.peer_cids.zero_len_spec()
            && !run[k + 1].slots[c].q.h3s.conn.paths.paths.path(p).mtu_failed,
    ensures
        !roads_told(run, units),
{
    hide(follows);
    reveal(roads_told);
    reveal(road_kept);
    if roads_told(run, units) {
        assert(road_told(run, units, k, c));
        let a = whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]];
        assert(led_there(run[k], run[k + 1], c, a, m)) by {
            assert(follows(a.take(m)));
        }
    }
}

/// It stayed, and no act says so right after the packet.
pub proof fn lemma_silent_stay_rejects(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, m: int)
    requires
        moving(run, units, k, c, m),
        on_road(run[k], run[k + 1], c),
        road(run[k + 1], c) != ev_peer(run[k + 1].hist[mover(run, units, k, c, m)->Opened_at]),
        ({
            let a = whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]];
            m == a.len() || !(a[m] is Path)
        }),
    ensures
        !roads_told(run, units),
{
    hide(follows);
    reveal(roads_told);
    reveal(road_kept);
    if roads_told(run, units) {
        assert(road_told(run, units, k, c));
        let a = whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]];
        assert(led_there(run[k], run[k + 1], c, a, m)) by {
            assert(follows(a.take(m)));
        }
    }
}

} // verus!
