# A reset that came after every byte had to end the connection (MM-148, cl-causes, 2026-12-25)

- **Defect**: `must_close` asked for a close as soon as the acts had a RESET_STREAM of a critical stream (`critical_closed`). A client may send all of its control stream with the FIN and then a RESET_STREAM. Our streams take the reset of a
  stream whose bytes are all here for nothing (RFC 9000 §3.2, "Data Recvd": an implementation is free to manage this situation as it chooses), and HTTP/3 closes when it reads the FIN. Between the two a datagram may leave that is no close, and the
  statement refused it.
- **Escape**: nothing proved that part of `must_close` of our lives (row mm-end-reset), and no critic lemma had a stream that was whole when the reset came.
- **Class**: "may close" and "must close" as one definition, as in MM-130 to MM-133 and MM-145. `critical_closed` serves `broken`, where a close for such a reset is right, and served `app_ends`, where it is not asked.
- **Fix**: `critical_ends`, the frames that must end the connection: a reset that came before every byte up to the end had (`reset_early`), or a STOP_SENDING for our control stream once something of it was sent. `broken` keeps `critical_closed`.
  So that nothing is lost by it, the whole stream is still to be read: `Duty::Read` and `Duty::Fin` excuse a reset stream only by `dropped`, which leaves out a critical stream that was not cut short, and its end closes (`uni_ends`).
- **Catch**: each of the two questions has its own predicate, and the breach of each is refused.
- **Evidence**: `critic/cut.rs`: `lemma_reset_after_all_rejects` (the history, accepted now), `lemma_cut_short_rejects` and `lemma_whole_unread_rejects` (the breaches), `lemma_both_ways` (frames of both kinds exist).
