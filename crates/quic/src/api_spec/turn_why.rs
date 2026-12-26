//! A connection ID out of use when a packet's turn came (`refusals::id_out`), by the connection's own record: the client had retired the ID it was given
//! before the packet was taken up (RFC 9000 §5.1.1, §5.1.2).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_view::{RxPkt, SpecConn};
use super::refusals::*;
use crate::cid::*;
use crate::datagram::{PathId, SpecPlain};
use crate::frame::SpecFrame;
use crate::rfc_conn::*;

verus! {

/// The record holds each packet marked, with its frames.
proof fn lemma_marked_frame(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, j: int, f: SpecFrame)
    requires
        0 <= j < took.len(),
        took[j],
        ps[j].frames.contains(f),
    ensures
        frames_of(rx_of(marked_pkts(path, now, sent, ps, took))).contains(f),
    decreases took.len(),
{
    let (n, u) = (took.len() - 1, took.drop_last());
    let m = marked_pkts(path, now, sent, ps, u);
    if j < n {
        assert(u[j]);
        lemma_marked_frame(path, now, sent, ps, u, j, f);
        let x = choose|x: int| 0 <= x < frames_of(rx_of(m)).len() && frames_of(rx_of(m))[x] == f;
        if took[n] {
            let r = m.push(RxPkt { path, now, sent, p: ps[n] });
            assert(r.drop_last() =~= m);
            assert(frames_of(rx_of(r))[x] == f);
        }
    } else {
        let y = RxPkt { path, now, sent, p: ps[n] };
        let r = m.push(y);
        assert(r.drop_last() =~= m);
        let x = choose|x: int| 0 <= x < ps[n].frames.len() && ps[n].frames[x] == f;
        assert(pkt_frames(y)[x].f == f);
        let z = rx_of(m).len() + x;
        assert(frames_of(rx_of(r))[z as int] == f);
    }
}

/// The client was given `c` as number `s`, and `c` is out of use when packet `i` has its turn: the record then has the RETIRE_CONNECTION_ID for `s`.
#[verifier::spinoff_prover]
pub proof fn lemma_id_out_told(v: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int, s: u64, c: Seq<u8>)
    requires
        conn_tied(v),
        v.v_phase_spec() is Open,
        id_given(v, s, c),
        0 <= i <= took.len(),
        id_out(v, ps, took, i, c),
    ensures
        frames_of(rx_of(v.rx_log + marked_pkts(path, now, v.out_log.len(), ps, took.take(i)))).contains(SpecFrame::RetireConnectionId(s)),
{
    let f = SpecFrame::RetireConnectionId(s);
    let m = marked_pkts(path, now, v.out_log.len(), ps, took.take(i));
    let (x, y) = (rx_of(v.rx_log), rx_of(m));
    lemma_rx_cat(v.rx_log, m);
    assert(frames_of(x + y) =~= frames_of(x) + frames_of(y));
    if frames_of(x).contains(f) {
        let j = choose|j: int| 0 <= j < frames_of(x).len() && frames_of(x)[j] == f;
        assert(frames_of(x + y)[j] == f);
    } else {
        lemma_given_active(v, s, c);
        let l = v.cids.local_cids;
        let e = choose|e: LocalEntry| #[trigger] l.active_spec().contains(e) && e.1@ == c && took_ret(ps, took, i, e.0);
        lemma_given_number(v, s, c, e);
        let j = choose|j: int| 0 <= j < i && #[trigger] took[j] && ps[j].frames.contains(f);
        assert(took.take(i)[j]);
        lemma_marked_frame(path, now, v.out_log.len(), ps, took.take(i), j, f);
        let z = choose|z: int| 0 <= z < frames_of(y).len() && frames_of(y)[z] == f;
        assert(frames_of(x + y)[frames_of(x).len() + z] == f);
    }
}

} // verus!
