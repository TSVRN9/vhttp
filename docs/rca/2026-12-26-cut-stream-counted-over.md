# A stream we reset was counted as over before the reset was acknowledged (MM-164, cl-owes3, 2026-12-26)

Found by cl-owes3, lifting `Duty::Streams` to the lives.

- **Defect**: `stream_over` took "all of our response is acknowledged, or our reset is" for the end of our side. Of a stream whose response was sent and acknowledged and which we then reset, it said over
  while the RESET_STREAM was still on its way. RFC 9000 §3.1: a RESET_STREAM moves the sending part to "Reset Sent", and only its acknowledgement to "Reset Recvd", the terminal state. A server that gives
  the client's credit back when the stream ends (§4.6 leaves the time to it) was refused for keeping it one round trip longer. A second case: the client stops a stream before the request on it was answered;
  we reset it, the client acknowledges, and the request still waits its turn behind output of other streams that the client's window holds back.
- **Escape**: the duty was in the statement and not in `lifted`: no proof of ours met it. The critic had a history for each side of the acknowledgement of a response, and none with a reset after it.
- **Class**: C6, a clause stricter than the RFC.
- **Fix**: of a stream we reset, `stream_over` asks that the reset be acknowledged, and that nothing written on another stream wait to be sent (`clogged`). Such output leaves as the client's window opens, so no
  server may keep the credit for ever.
- **Catch**: `Duty::Streams` is `master::lifted`: the server ensures it of its own lives (`home_over::lemma_opens_quiet`), so a clause it cannot keep does not verify. The critic refuses a server that waits with
  the client's request streams used up and all but one of them over (`critic/rests_sent.rs`: `lemma_waited_streamless_rejects`; `critic/debt.rs`: `lemma_one_stream_holds_all_rejects`), and has the new history
  (`lemma_cut_on_way_over_rejects`).
