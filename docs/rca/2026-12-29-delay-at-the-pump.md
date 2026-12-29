# Persistent congestion was judged by the delay held at the pump (C12)

**Defect.** RFC 9002 B.8 judges persistent congestion in OnPacketsLost, by `max_ack_delay` as it is when the packets are declared lost. quic read it at the pump that took the batch's last record, and
`master::persistent_loss` at the `Counted` of the pair's second packet. The shell takes a datagram between two backlog steps, so the client's transport parameters can arrive between the loss and either reading.
History: the server answers with a HelloRetryRequest; the client acknowledges it (the RTT sample) and holds its second ClientHello while the server sends two more ack-eliciting Initial packets; they are
declared lost in one batch; the second ClientHello, with a `max_ack_delay` above 25 ms, is processed before the batch's last record is taken. The duration grows, and the server keeps its window where the RFC
demands the minimum one.

**Escape.** The statement and the code made the same reading, so every proof held. The argument that the two readings agree (docs/rca/2026-12-28-params-after-a-retry.md) was prose and false of a retry.

**Class.** C12 (the statement's semantics were not the RFC's).

**Fix.** Code and statement together, since the delay may go up or down from the default. A lost batch keeps the delay held when it was declared (`SpecRecBatch::mad`; exec keeps it folded into the batch's
duration bases) and `pc_apply` judges by it. `Act::Lost` carries it, `master::lost_ok` holds it to `their_mad` at that act, and `persistent_loss` reads the delay of the pair's second packet's `Lost` act
(`mad_of`). `mad_held` and `params_first` are gone: `home_excepted::lemma_counted_upto` needs no premise on the delay.

**Catch.** `lost_ok` now states at which act the delay is read, and `lemma_counted_upto` has no delay premise, so a server that reads a later value no longer proves `home_judged::judged_all`.

**Evidence.** `quic` test `parameters_after_a_loss_do_not_change_its_persistent_congestion`: before the fix 6000 bytes go after the lot is judged, after it at most the minimum window.
