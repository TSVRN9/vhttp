//! Which streams an open connection was asked to stop sending on (RFC 9000 §19.5): the client's STOP_SENDING for a receive-only stream, or for one
//! of ours that is not created, ends the connection, and of ours only the control stream is ever created (`stream_id::OPEN_UNI`). Proof only.
use vstd::prelude::*;

use crate::api_spec::conn_view::RxPkt;
use crate::codes::STREAM_STATE_ERROR;
use crate::datagram::SpecOutDatagram;
use crate::frame::SpecFrame;
use crate::rfc_close::stream_must;
use crate::rfc_conn::*;

verus! {

/// Every STOP_SENDING of `fs` is for a request stream or our control stream.
pub open spec fn stops_known(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> ((#[trigger] fs[i]) matches SpecFrame::StopSending { stream_id, .. } ==> stream_id % 4 == 0 || stream_id == 3)
}

/// So of the packets `l`, none of whose frames had to end the connection.
#[verifier::spinoff_prover]
pub proof fn lemma_stops_known(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>)
    requires
        all_judged(p, l, log),
    ensures
        stops_known(frames_of(rx_of(l))),
{
    assert forall|i: int| 0 <= i < l.len() implies pkt_judged(p, #[trigger] l.take(i), log, l[i]) by {}
    lemma_stops_upto(p, l, log, l.len() as int);
    assert(l.take(l.len() as int) =~= l);
}

proof fn lemma_stops_upto(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, n: int)
    requires
        0 <= n <= l.len(),
        forall|i: int| 0 <= i < l.len() ==> pkt_judged(p, #[trigger] l.take(i), log, l[i]),
    ensures
        stops_known(frames_of(rx_of(l.take(n)))),
    decreases n,
{
    if n > 0 {
        lemma_stops_upto(p, l, log, n - 1);
        let (q, x) = (l.take(n - 1), l[n - 1]);
        assert(l.take(n).drop_last() =~= q);
        assert(pkt_judged(p, q, log, x));
        let (g, g2) = (rx_of(q), rx_of(l.take(n)));
        assert(g2 == g + pkt_frames(x));
        assert forall|i: int| 0 <= i < g2.len() implies ((#[trigger] frames_of(g2)[i]) matches SpecFrame::StopSending { stream_id, .. } ==> stream_id % 4
            == 0 || stream_id == 3) by {
            if i < g.len() {
                assert(frames_of(g)[i] == frames_of(g2)[i]);
            } else {
                assert(!frame_must(p, g2.take(i), log.take(x.sent as int), g2[i], STREAM_STATE_ERROR));
            }
        }
    }
}

} // verus!
