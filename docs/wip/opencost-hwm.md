WIP cl-opencost: the streams' high-water mark. The breach stands: open_to_b is unchanged.

DONE
- Step 1, in the tree: a fresh part is one value (`fresh` specs, `r == fresh(..)` ensured by each `new`; byteq ByteQueue of
  capacity 0 is `none()`). Module-checked: byteq/queue on seeds 0-4; the `new` fns and quic/flow on seed 0.
- Step 2, half, NOT in the tree (nothing calls it yet): docs/wip/opencost-gaps.patch adds streams/gaps.rs, `Gaps`: the created
  and unbuilt streams of one type, by id / 4, with find_b, add_b (one node at the right end) and cut_b (one stream out), each
  O(log n). Module-checked on seeds 0-4, dearest fn cut_b at 71%. It uses two trees (one Gaps per peer type), not the
  one type-major tree of point 2. c_cut() = 627, so a build is about 627 + 473 + 11 = 1,111.
LEFT: points 2 to 6 below, then the strict clause. To keep the proofs that stand, rename today's EntryMap to an inner map
  of built entries and put the new EntryMap around it: { inner, two Gaps, n, Ghost view }, with sum(view, 9) ==
  sum(inner@, 9) and the pending sets exact for the view because a fresh entry is idle. The non-budget twins need Gaps
  ops with a ghost cost too: Gaps has the budget forms only.

THE DESIGN (from reading the code; items marked (unproved) are arithmetic only)

THE BREACH (confirmed by reading)
streams/map.rs open_to_b loops open_one_b (a map insert, c_open1() = 475) for every id from peer_opened to the frame's.
stream_frame_b pays it as c_sframe(f) + the fall of open_debt: amortized. The non-budget twin open_to loops the same way.

DESIGN: only emap.rs learns of unbuilt entries; EntryMap@ stays the LOGICAL sequence, exactly equal over a build.
1. (DONE) Make a fresh entry's value determinate, so that building it changes no view. RecvStream::new is (Ring.slots None,
   Reassembly, RecvCredit: plain fields). SendStream::new is but for buf: ByteQueue::new(0), a Vec, which has no
   extensional equality in vstd. Make byteq ByteQueue.buf an Option<Vec<u8>>, None exactly when c == 0 (about six fns in
   queue.rs). Then add to each `new` an ensures `r == fresh(..)` (closed spec): Ring, Reassembly, RecvCredit,
   SendCredit, RangeSet, PieceSet, RecvStream, SendStream. Ghost id of a fresh entry is then free to choose.
2. EntryMap: keep t (built entries) and the three pending sets; add `gaps: Tree<Gap>`, Gap { lo, hi, window, max }, keyed
   in a type-major key (id / 4, plus 2^62 for client uni, so a gap's ids are consecutive), and a Ghost<Seq<Entry>> as
   the view. n counts logical entries. The gap carries the windows, so Streams::wf needs no new conjunct.
   Invariant: view sorted by id; a view entry is a node of t, or is fresh(id) with id in one gap; gaps disjoint, not
   empty. A fresh entry is due in no set (ent_idle), so a due entry is built.
3. open_to_b(id): if opened < id / 4, insert ONE gap node [opened, id / 4), then open_one_b(id). Proof: a ghost induction
   over the gap's length, each step the existing lemma_open_one / lemma_tidy_insert / lemma_part_push / lemma_push_flight
   on ghost Streams values whose gap node has its hi set (a spec fn that sets a tree value at a key, seq updated).
   Needs a spec fn in stream_id.rs for "StreamIds with n opened". Do the same to open_to.
4. em_swap*: on an unbuilt id split its gap (one swap, at most one node added or one removed) and insert the new entry.
   The first swap of every pair puts in a placeholder with no parts (not due), so it does no set insert.
   New premise on em_swap (internal): built(k) or the entry put in is idle; ensures built(k) after.
5. em_get(&self) cannot return an unbuilt entry: an Option, None meaning view[i] is fresh. Callers: send.rs 153, 189, 219,
   326, 662, 817, 995; release.rs 48, 133; take.rs 675, 738; map.rs gc and gc_b (fresh is not terminal: not done);
   test_support.rs 24; poll.rs 2425, 2518, 2610 (key came from a pending set, so built). poll.rs 197..871 walks with
   em_first/em_next (the non-budget poll_frames): em_next must take the least of t and both gap kinds, or skip unbuilt.
   em_first_b, em_next_b, em_from_b have no caller outside emap.rs.
6. dead.rs: with t empty and gaps left, reap drops one whole gap node (the measure falls by its length). wf_dead: pending
   sets hold at most seq(t).len() keys. Gap nodes are fewer than unbuilt entries, so ents_bytes still covers them.

COST (unproved; pinned constants must not grow)
- c_find() == 12 is pinned, but a miss in t needs a second descent (to about 21). Room: min_nodes(10) = 143 > 111, so real
  height is at most 9, not map_ht() = 10; em_get costs about 10 where its contract says c_swap() = 1859; em_swap's
  three set updates cost 56 * 10 each, not 56 * 11. State tighter ensures on em_get* and em_swap*, and let find_b say more.
- A build is about 1,100 (gap split at most 627, entry insert 473, 11). c_srx_at has 3 * c_swap(), one of them gc's read, so
  c_sframe(f) as it stands should cover a build.
- open_ask / asked: a build asks for an entry node and at most one gap node; frame_ask() and 6 * node_bytes::<()>() have no
  room for them. NOT resolved: acks and losses on an unbuilt id must not build (peek, then nothing to do).

THEN THE STRICT CLAUSE
stream_frame_b and on_frame_b gain `old(bud).n() - final(bud).n() <= c_sframe(f@)` with no open_debt; the debt clauses follow
from it (no frame raises open_debt). Lift it through conn/rx.rs (31 places name open_debt or open_ask), rx_frames.rs,
rx_gone.rs, rx_cost.rs, and drop `+ open_debt() + c_open()` from the premises there.
