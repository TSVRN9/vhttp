//! What the statement says of congestion control and the round trip on a client's new path (docs/areas, mastercheck):
//! RFC 9000 §9.4.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{cc_init, rtt_init};

verus! {

/// MM-35 (fixed): the packet `x` confirms the address `to`, and a window or an estimate for `to` is kept.
pub proof fn lemma_validation_resets_nothing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr)
    requires
        x matches Act::Opened { p, .. } && p.kind is OneRtt,
        !validated(h, a, to),
        validated(h, a.push(x), to),
    ensures
        cc(h, a.push(x), to) == cc_init(0),
        rtt(h, cfg, l, a.push(x), to) == rtt_init(),
{
    assert(a.push(x).drop_last() =~= a);
    let fs = x->Opened_p.frames;
    assert(fs.take(fs.len() as int) =~= fs);
    assert(cut_to(x, fs.len() as int) == x);
    assert(confirms(h, a.push(x), to));
    assert(a.push(cut_to(x, fs.len() as int)) == a.push(x));
    assert(rtt_acked(h, cfg, l, a, x, fs.len() as int, to) == rtt_init());
}

/// MM-36 (fixed), which was too strict: the loss of a packet that only probes a path leaves the window.
pub proof fn lemma_probe_loss_counts_rejects(h: Seq<Ev>, a: Seq<Act>, to: Addr, y: Pkt)
    requires
        find_pkt(pkts(h, a), y.k, y.pn) == Some(y),
        y.probe,
        !is_acked(a, y.k, y.pn),
    ensures
        cc(h, a.push(Act::Counted { k: y.k, pn: y.pn, grow: false }), to).cwnd == cc(h, a, to).cwnd,
{
    let x = Act::Counted { k: y.k, pn: y.pn, grow: false };
    assert(a.push(x).drop_last() =~= a);
}

} // verus!
