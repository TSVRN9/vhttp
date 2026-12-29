//! What a client learns of a stream being over (RFC 9000 §4.6): a sending part all of whose bytes and end, or whose RESET_STREAM, it
//! acknowledged is at its end (`lemma_heard_over`, `lemma_cut_over`), and the credit out for streams is no less than the streams it opened
//! that have not left (`lemma_open_few`).
use super::told_use::*;
use super::*;
use super::count::*;
use crate::send_stream::is_reset;
use crate::sent::RecFrame;

verus! {

pub proof fn lemma_heard_over(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.tx_part(id) is Some,
        !s.send_reset(id),
        s.marks_spec().heard.contains(Claim::End { id }),
        forall|o: nat| o < s.ends_spec()[id] ==> s.marks_spec().heard.contains(#[trigger] byte(id, o)),
    ensures
        s.tx_part(id)->0.state() is DataRecvd,
{
    lemma_part_says(s, id);
    let p = s.tx_part(id)->0;
    assert forall|o: nat| o < p.sent_end_spec() implies #[trigger] p.ackd(o) by {
        assert(s.marks_spec().heard.contains(byte(id, o)));
    }
    p.lemma_all_heard();
}

pub proof fn lemma_cut_over(s: Streams, id: u64, code: u64, final_size: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.tx_part(id) is Some,
        s.marks_spec().heard.contains(is(RecFrame::ResetStream { id, code, final_size })),
    ensures
        s.tx_part(id)->0.state() is ResetRecvd,
{
    let k = lemma_part_entry(s, id);
    lemma_told_ent(s, k);
    assert(reset_heard(id, s.marks_spec()));
}

/// A part we reset and whose RESET_STREAM was never told is at its end: all it had sent came through first.
pub proof fn lemma_uncut(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.tx_part(id) is Some,
        s.send_reset(id),
        !reset_said(id, s.marks_spec()),
    ensures
        s.tx_part(id)->0.state() is ResetRecvd,
        s.marks_spec().got.contains(Claim::End { id }),
        s.fin_sent(id),
{
    let k = lemma_part_entry(s, id);
    lemma_told_ent(s, k);
    let p = s.tx_part(id)->0;
    p.lemma_wf();
    super::poll::lemma_clear_of(s);
    lemma_part_reset(id, p, s.marks@);
    reveal(wf_fins);
    assert(fin_of(s.entries@[k]));
}

/// A request stream has a sending part until it leaves.
pub proof fn lemma_no_part(s: Streams, x: u64)
    requires
        s.wf(),
        x % 4 == 0,
        s.rx_ended(x),
        s.tx_part(x) is None,
    ensures
        s.is_removed(x),
{
    s.lemma_rx_history();
    reveal(wf_entries);
    if !s.is_removed(x) {
        assert(s.rx_spec(x).events.len() > 0);
        assert(s.rtr@.contains_key(x));
        let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == x;
        lemma_part_at(s, k);
        assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
    }
}

proof fn lemma_ent_sum(s: Seq<Entry>, b: bool)
    requires
        ids_distinct(s),
    ensures
        ent_ids(s, peer_bits(b)).len() == sum(s, kq(b)),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        let e = s.last();
        let c = peer_bits(b);
        assert(ids_distinct(p)) by {
            assert forall|j: int, k: int| 0 <= j < p.len() && 0 <= k < p.len() && j != k implies (#[trigger] p[j]).id != (#[trigger] p[k]).id by {
                assert(s[j].id != s[k].id);
            }
        }
        lemma_ent_sum(p, b);
        lemma_ent_ids_has(p, c, e.id);
        if has_id(p, e.id) {
            let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == e.id;
            assert(s[k].id != s[s.len() - 1].id);
        }
        assert(sum(s, kq(b)) == sum(p, kq(b)) + val(e, kq(b)));
        assert(val(e, kq(b)) == if e.id % 4 == c { 1int } else { 0 });
    }
}

/// The streams opened, less the credit given back, are those that have not left.
pub proof fn lemma_open_few(s: Streams, b: bool)
    requires
        s.wf(),
    ensures
        s.ids_spec().peer_opened_spec(b) - s.ids_spec().peer_credit_spec(b).consumed_spec() <= s.peer_open(b).len(),
        s.ids_spec().peer_opened_spec(b) <= s.peer_limit(b) == s.ids_spec().peer_credit_spec(b).limit_spec(),
        s.ids_spec().peer_credit_spec(b).window_spec() == s.init_max_streams(b) <= s.peer_limit(b),
        s.ids_spec().peer_credit_spec(b).cap_spec() == crate::codes::MAX_STREAMS_LIMIT,
        forall|x: u64| #[trigger] s.peer_open(b).contains(x) ==> x % 4 == peer_bits(b) && x / 4 < s.ids_spec().peer_opened_spec(b) && !s.is_removed(x),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_entries);
    s.ids.lemma_wf();
    assert(s.ids.peer_side_ok(b));
    let c = peer_bits(b);
    let o = s.ids.peer_opened_spec(b) as nat;
    let es = s.entries@;
    assert(s.ids.peer_limit_spec(b) <= crate::codes::MAX_STREAMS_LIMIT);
    assert(crate::codes::MAX_STREAMS_LIMIT <= 0x1000_0000_0000_0000) by (compute_only);
    lemma_ent_sum(es, b);
    s.lemma_peer_room();
    let ent = ent_ids(es, c);
    assert forall|x: u64| #[trigger] s.peer_open(b).contains(x) implies x % 4 == c && x / 4 < o && !s.is_removed(x) by {
        assert(s.rx_live(x));
    }
    assert(ent.subset_of(s.peer_open(b))) by {
        assert forall|x: u64| #[trigger] ent.contains(x) implies s.peer_open(b).contains(x) by {
            lemma_ent_ids_has(es, c, x);
            let k = choose|k: int| 0 <= k < es.len() && (#[trigger] es[k]).id == x;
            assert(created(s.ids, es[k].id));
            assert(s.rx_live(x));
        }
    }
    vstd::set_lib::lemma_len_subset(ent, s.peer_open(b));
}

} // verus!
