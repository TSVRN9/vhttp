# A record given up for room halved the window (C7)

**Defect.** RFC 9002 §6.2: "A PTO timer expiration event does not indicate packet loss and MUST NOT cause prior unacknowledged packets to be marked as lost". With an owed
probe, a full record table and an idle pump, `evict_rec_b` pushes the oldest record to the backlog as lost. The pump then ran `cc_on_lost` on it like on any lost packet:
window halved, recovery period begun, and the record could join a persistent-congestion period, with neither threshold of §6.1 met.

**How the theorem missed it.** It did not: the run's statement said so (`LdAct::Evicted`, "given up unproved lost"), with the row `dq-evict-as-lost` open. The proof
followed the code, and the code reused the loss path for something that is not a loss.

**Class.** C7, a MUST NOT of the RFC carried as a row instead of a clause: the run's theorem listed the step and nothing said what it may not do to the controller.

**Catch.** `RecSpaces::evict_b` and `evicted_step` give the record up set aside (`api::recovery::set_aside`: `path_datagram`), so the controller reads no congestion in it, and
`lemma_set_aside_no_signal` says so: `cc_on_lost` keeps all but the bytes in flight, and `pc_eligible` is false. Making the branch dead instead was refused: the table can be
filled by packets the peer never acknowledges. The frames are still owed again and the packet still leaves flight, as `told` says for the ledger.

**Left.** The log still calls the fate `lost`: the packet's frames are resent. The record table's size bounds how often this happens, not a clause.
