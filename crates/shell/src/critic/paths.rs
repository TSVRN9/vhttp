//! What the statement says of congestion control and the round trip on a client's new path (docs/areas, mastercheck):
//! RFC 9000 §9.4.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{cc_init, rtt_init};
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;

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

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.
/// MM-191 (fixed): a CONNECTION_CLOSE goes to `to` with the client's ID `ps[j].dcid`, which only went to other addresses, none joined to `to` by the client's
/// own packets. Whoever sees both paths links them by it.
pub proof fn lemma_close_links_paths_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    j: int, n: int, x: Addr)
    requires
        ps[j].dcid.len() > 0 && !twice_given(h, a, ps[j].dcid),
        0 <= n < a.len() && sent_with(h, a[n], ps[j].dcid, x),
        forall|m: int, y: Addr| 0 <= m < a.len() && #[trigger] sent_with(h, a[m], ps[j].dcid, y) ==> y != to && !same_id(h, a, to, y),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
    assert(!id_goes(h, a, ps[j].dcid, to));
}

/// MM-192 (fixed), which was too strict: the client moved from `x` to `y` and on to `z`, and its packets from `x` and `y` had one ID, those from `y` and `z`
/// another. We may keep the ID `c` at each step (RFC 9000 §9.5), though no ID of its own joins `x` and `z`: it may go to `z` if `y` and `z` are joined and
/// it could go to `y`.
pub proof fn lemma_every_address_joined_rejects(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, y: Addr, z: Addr)
    requires
        cid_for(h, a, c, y),
        same_id(h, a, z, y),
    ensures
        cid_for(h, a, c, z),
{
    assert forall|n: int, w: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, w) implies w == z || c.len() == 0 || same_id(h, a, z, w)
        || twice_given(h, a, c) by {
        if w != y && c.len() > 0 && !twice_given(h, a, c) {
            lemma_joined(h, a, z, y, w);
        }
    }
}

proof fn lemma_joined(h: Seq<Ev>, a: Seq<Act>, z: Addr, y: Addr, w: Addr)
    requires
        same_id(h, a, z, y),
        same_id(h, a, y, w),
    ensures
        same_id(h, a, z, w),
{
    let s = choose|s: Seq<Addr>| #[trigger] id_chain(h, a, s) && s[0] == z && s.last() == y;
    let t = choose|t: Seq<Addr>| #[trigger] id_chain(h, a, t) && t[0] == y && t.last() == w;
    let b = s + t.skip(1);
    let m = s.len() as int;
    assert(b.len() == m + t.len() - 1);
    assert forall|i: int, k: int| 0 <= i && k == i + 1 && k < b.len() implies one_id(h, a, #[trigger] b[i], #[trigger] b[k]) by {
        if k < m {
            assert(one_id(h, a, s[i], s[k]));
        } else {
            assert(b[k] == t[k - m + 1]);
            assert(b[i] == t[i - m + 1]);
            assert(one_id(h, a, t[i - m + 1], t[k - m + 1]));
        }
    }
    assert(b[0] == z && b.last() == w);
    assert(id_chain(h, a, b));
}

} // verus!
