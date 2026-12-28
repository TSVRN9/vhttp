# Persistent congestion was judged by an estimate later than the loss (2026-12-28)

- **Defect**: loss recovery detects a lot of lost packets, queues it, and the controller takes it a record at a time. The persistent congestion
  duration was computed when the lot's last record was taken (`rec_step_pump`, from `v.rtt` and the `mad` of that step), so an RTT sample or a
  `max_ack_delay` that came after the loss could lengthen it and hide persistent congestion, or shorten it and declare one that did not hold.
  RFC 9002 B.8 computes it in OnPacketsLost, at the declaration.
- **Mended**: each lost batch keeps the durations of the moment it was declared lost (`SpecRecBatch::durs`, `batch_new`), and `pc_apply` judges
  by them.
- **Escape**: the statement read the same late estimate (`persistent_loss` by `rtt(..a..)` of all the acts so far), so the clause agreed with the
  code and nothing in either said when the duration is fixed.
- **Class**: a quantity the RFC fixes at one event, read from state at a later one.
- **Catch**: `master::lost_duration` fixes the duration at the act that first declared the packet lost, `persistent_loss` compares by it, and
  `shell::priced` proves every queued lot waits with it (`home::sync` carries `priced`). A server that reads the estimate at the pump does not
  satisfy `lemma_priced_keep`/`lemma_priced_lost`, so `master` does not verify.
- **Statement**: the `Persist` arm of `acts_allowed` and `Duty::Persist`, both by `persistent_loss`.
- **Evidence**: the proofs above. A critic that refuses the old history (a later sample excusing a loss-time persistent congestion) is not written.
