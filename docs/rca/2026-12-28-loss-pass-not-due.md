# The loss timer ran the loss pass in spaces that were not due (mm-persist-all, 2026-12-28)

- **Defect**: RFC 9002 A.9's `OnLossDetectionTimeout` runs `DetectAndRemoveLostPackets` in the one space that `GetLossTimeAndSpace` names, whose
  loss time is reached. `rs_loss_all` (crates/quic/src/conn/timers.rs) ran it in all three spaces at every expiry. In a space that was not due the
  pass can still lose packets, since its delay is taken from the estimate of now and not from the one its loss time was set by. Then two lots
  of one space could be declared lost with no acknowledgment and no reached loss time between them.
- **Found**: by argument, when the converse of `ld_persist::theorem_persistent` was stated: "two steps that declare packets of a space lost have something
  between them" was false of the code. It was not reproduced with a test.
- **Escape**: the steps' relation (`ld_run::ready`) said when a packet is late enough to be lost, and not when a pass may run: any pass was allowed at any
  time.
- **Class**: C20, RFC scope: a rule for one packet number space applied to all of them.
- **Fix**: `rs_loss_due` runs the pass only in a space whose loss time is reached.
- **Catch**: proof obligations. `ready` allows `Lost` only after an ACK frame that newly acknowledged a packet of the space, or once its loss time is
  reached; `RecSpaces::on_lost_b` requires it, so the old loop no longer verifies. `timed_anew` says that each pass sets the space's loss time next.
- **Statement**: no clause of `master` refuses the old behaviour by itself: `lost_allowed` judges each packet, not the pass. Clause B7 needs it for the lots of
  RFC 9002 §7.6.2 (`lost_together`).
- **Evidence**: `ld_lots::theorem_lots` rests on `ready`; without the due clause its last case has no contradiction.
