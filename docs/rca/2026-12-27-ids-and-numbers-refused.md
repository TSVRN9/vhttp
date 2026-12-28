# Three more clauses refused a lawful server: an ID given twice, a client that moves twice, a handshake refused late (MM-198, MM-199, MM-200, cl-actok, 2026-12-27)

- **Defect**:
  1. MM-198: a client gave one connection ID under two sequence numbers. `packet_allowed` refused the server's packets under that ID while the first number was being retired, and `cid_for` refused them at a second address. RFC 9000 §19.15 says that a server MAY treat it as an error, so it need not notice.
  2. MM-199: a client moved from address A to B under one ID of ours, then to C under another, and gave no new ID of its own. A server that kept using the client's ID at B (§9.5 lets it) was refused at C, though the ID was the current one at B.
  3. MM-200: TLS said that the handshake was complete and refused a later message. If the Handshake key had sealed all it may, `spent` let nothing go any more, not even the close for that message, because `discarded` reads TLS's state after the refusal. Also, before any acknowledgment `spent` stopped one packet earlier than `packet_allowed` does.
- **Escape**: each clause was written from the sentence of the RFC that forbids, and tried on the histories of a client that keeps the rules or breaks one once. None was derived for the server's own lives before.
- **Class**: C12: a clause that refuses a lawful server.
- **Fix**: `twice_given` excuses such an ID and no other; `same_id` is a chain of addresses (`id_chain`), two neighbours each with packets under one ID of ours; `spent` asks `space_done` of a space, and its last arm (`untold`) stops where four bytes tell no next number.
- **Ruling not followed to the letter**: `cl-spent-ack` was ruled with 2^32 packets before the first acknowledgment, as its row proposed. The row was out of date: since 02a580034 quic and `packet_allowed` both stop at 2^31 there (Appendix A.2 doubles). With 2^32 in `spent`, a server between the two could be owed a packet that `packet_allowed` refuses. So `spent` has 2^31.
- **Catch**: proofs over every life: `act_ok::lemma_id_arm` (the retired IDs), `sent_from::lemma_dgram_from` (`untold`). For the chain `sent_ids::lemma_dgrams_under` with `one_road::road_let` (row mm-id-chain): each ID of ours used on a path is an event of the path's history (`AmpEv::Used`), backed by a packet of the log.
- **Evidence**: accepted: `critic::ids::lemma_given_twice_rejects`, `lemma_moved_twice_rejects`, `critic::spent::lemma_refused_later_rejects`; still refused: `critic::ids::lemma_own_retired_rejects`, `lemma_linked_rejects`, `critic::spent::lemma_untold_sent_rejects`.

## Later (2026-12-28): what the fixes let through

A review found that three of the clauses let more go than the RFC does. All are narrowed:

- MM-198: `packet_allowed` took any packet under an ID given twice while one of its numbers was retired. It now asks for a number that gave the ID and that neither side has retired, nor retires in this packet (`held_id`).
- MM-200: `discarded` reads TLS's state, which is `Failed` once TLS refused a message after the handshake was complete. So `packet_allowed`, `sealed_ok` and the duty to close (`Duty::Close`) took the Handshake keys for live again, against RFC 9001 §4.9.2. They read `space_done` now (`Complete` was said once), and the close for that message is owed in 1-RTT. The server did so already: quictls keeps that 1-RTT is live once `Complete` was said (`done_stays`) and seals with no key left behind (`sealed_in_use`).
- MM-202: the clause let stream data go from "Data Recvd" while the acknowledgment waited to be taken in. RFC 9000 §3.3 forbids it, so the clause asks it again, and the server's shortfall is row mm-resent-acked.

Class: a clause that reads TLS's state after a refusal. Those that let a packet or a close go read `space_done` or `tls_over` now (`discarded` is left where the clause is of what was received, or of loss recovery); `critic/clauses.rs` keeps the two breaches (`lemma_keys_back_rejects`, `lemma_failed_after_silent_rejects`).
