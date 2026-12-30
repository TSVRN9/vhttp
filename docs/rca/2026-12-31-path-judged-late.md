# A path's lost lot was judged at its last record, after the path could be reset or dropped (C6)

**Defect.** The controller takes one record of a lost batch a pump and judged the 1-RTT space's persistent congestion at the
batch's last record. A client that moved has paths that are not yet validated. A datagram read between two takes can validate such
a path, which resets its controller and starts an epoch (RFC 9000 §9.4), or make the server forget it. The records of the old
epoch are then eligible for nothing, so no persistent congestion was ever declared for two packets that the controller had
already taken. The statement judges a pair when the controller takes the second of the two (`persistent_judged`), so it demanded
a `Persist` that the server never gave. The window itself came out the same, since the reset replaced it; what was missing was the
response at the time RFC 9002 B.8 makes it.

**Escape.** Every proof of the demand was of a client that stayed at one address, whose path is never reset or dropped after it
has data in flight. The discardable spaces had the same shape and were mended (docs/rca/2026-12-29-lot-judged-late.md), for the
discard alone.

**Class.** C6: a judgement made later than the fact it rests on is complete, with a guard that reads the present. The earlier fix
named one event between two takes (a discard) and not the others that change what the guard reads.

**Fix.** Every take of a lost batch judges, on each path, the records taken, and declares where those taken before showed nothing
(`quic::api::recovery::pc_before`, `pc_apply`). One path is left to the batch's last record in the 1-RTT space: the connection's
first, which is validated by the handshake, so it is never reset again, and is never forgotten. It is kept so because a
congestion event taken after a mid-batch collapse halves from the minimum window, which lowers `ssthresh` further than
RFC 9002 B.8 does in one call; on any other path that is accepted, as it is for the Initial and Handshake spaces.

**Catch.** `home_judged::lemma_declares_on`: a take declares, on any path, what two of the packets taken show there, where the
takes before it showed nothing; with `pc_before` as it was the lemma is false off the first path. It is a step, not yet the whole
catch: that every pair seen on such a path has its `Persist` over a run is open (row mm-rec-paths, docs/areas/cl-lotmoved.md),
and until then `master` does not refuse this history of a client that moved.

**Statement.** Unchanged.
