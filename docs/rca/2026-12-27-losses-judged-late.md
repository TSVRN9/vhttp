# Persistent congestion was judged by a round trip measured after the loss (mm-persist-all, cl-actok, 2026-12-27)

- **Defect**: loss recovery declares packets lost in one step and hands them to the congestion controller later, one a step; whether they show persistent congestion was decided when the last one was taken, by the RTT estimate held then. A datagram handled in between can bring a sample that
  raises `rttvar`: the duration is then longer than the two packets lie apart, and the window is halved where RFC 9002 §7.6.2 wants the minimum window. The other way round, a sample that shortens the duration gave a persistent congestion that the losses did not show.
  RFC 9002 B.8 judges in `OnPacketsLost`, "invoked when DetectAndRemoveLostPackets deems packets lost".
- **Escape**: `ld_persist::theorem_persistent` and the clause `master::persistent_loss` both read the estimate "now", each of the step it was said of, so spec and code agreed with each other and not with B.8. It showed when `act_ok` had to say that no persistent congestion is left out: the clause judges at
  another step than quic does, and there was no estimate that both could mean.
- **Class**: C12, a clause that takes the state of the step it is said at for the state of the event it is about. The queue between the two is the implementation's own, and the RFC's pseudocode has none.
- **Fix**: a batch of losses keeps the RTT estimates of the step that declared it (`SpecRecBatch.est`, in the code four base durations a batch), and `pc_apply` judges by those. `Act::Lost` carries the estimate, `lost_ok` checks that it is the one after the frame that decided the loss
  (`est_lost`), and `persistent_loss` takes the duration by it (MM-188).
- **Cost**: each connection keeps 32 KB more in its recovery queues; its cap `conn_mem_cap` rose by 8 KiB to 0x42_2000, and the server's share `mem_h3s` is as it was.
- **Catch**: `ld_verdict::ruled` ties the batch's estimate to the `Lost` step's, `ruling::lemma_verdict_right` ties that to the clause's fold, so neither can be read at another time again. The other marks that a batch's judgment reads were looked at: `floor` and `acked_before` are of the
  `Lost` step already, `first_sample_time` does not change while the path stays.
- **Evidence**: tests/cwnd_use.rs `a_sample_after_the_loss_does_not_undo_it`: 4942 bytes go out on the code before the fix, 2400 at most now. Critics: `rtt::lemma_loss_by_another_estimate_rejects`, `rtt::lemma_later_sample_judges_rejects`; the lossy run of `critic/get` is accepted with its estimate.
