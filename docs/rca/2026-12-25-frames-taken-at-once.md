# The statement read a packet's ACK frames all at once (MM-143, cl-stmt, 2026-12-25)

- **Defect**: `loss_wait`, the number the loss timer waits by, was the largest that any ACK frame of a packet with news names. RFC 9002 A.7 takes the frames one by one, and does nothing with one that newly acknowledges nothing.
  Packets 5 and 6 are in flight, 7 held only an ACK; the client's packet has ACK{5} and then ACK{7}. No timer is set (nothing in flight lies below 5), so the probe timeout may expire; the statement had 6 wait for its loss time, and
  refused the `Pto` (row mm-loss-frames).
- **Escape**: `act_ok` is an open conjunct, and what was proved of our lives (`pto_due`) was said only of packets with one ACK frame (`singles`), so the proof stepped round the case instead of failing on it.
- **Class**: C6. A premise that a proof needs and no RFC sentence gives is a finding on the statement: here it named the defect.
- **Fix**: `waited`: the largest acknowledged when the last frame that was news had been taken. `loss_wait` reads it.
- **Catch**: a proof. `pto_due` is proved of our lives with no premise on the frames (`home_wait::lemma_lately_ack`, `home_pto::lemma_pto_is`), and `singles` is gone.
- **Evidence**: `critic/lawful.rs`: `lemma_old_ack_waited_rejects` (the history, accepted now), `lemma_pto_beside_news_rejects` (a probe timeout beside a packet that news passed, refused).
