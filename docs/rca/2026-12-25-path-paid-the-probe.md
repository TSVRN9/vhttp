# A datagram that validated a path paid for a probe (MM-147, cl-stmt, 2026-12-25)

- **Defect**: `probes`, the datagrams a probe timeout lets past the window, fell by one for each datagram with an ack-eliciting packet. One that only holds PATH_CHALLENGE or PATH_RESPONSE is no probe: our server holds it to the window and still
  owes the probe. Two of them, and the count was 0: the probe was refused past the window, and so was the giving up of a packet in its place (RFC 9002 §6.2.4), as `lost_ok` read that count (row mm-evict-probes). The same count was too
  loose the other way: a path's datagram could go past the window as a probe.
- **Escape**: `verdict_ok` was proved with `|| had_pto(a)` where the count did not fit, and `sent_allowed`'s use of it is not proved of our lives.
- **Class**: C6. One count for two rules: how many datagrams a timeout lets past the window (two), and whether a space still waits for its probe (yes or no, by space).
- **Fix**: `unprobed`: a space waits from the timeout until an ack-eliciting packet of it leaves that does more than validate a path. `lost_ok` reads it. `can_probe` says which datagrams use the allowance; the others are held to the window and
  the burst limit.
- **Catch**: two predicates; the breach of each is refused. The proof for our lives is `crates/shell/src/probe_at.rs`.
- **Evidence**: `critic/lawful.rs`: `lemma_path_pays_probe_rejects` with `lemma_evict_may` (the history, accepted now), `lemma_evict_probed_rejects`, `lemma_path_past_window_rejects` (the breaches, refused).
