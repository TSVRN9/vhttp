# A close that no packet caused, and a datagram kept from before, hid another connection's reset token (2026-12-31)

- **Defect**: a datagram whose first bytes name connection `b` and whose last 16 are `c`'s Stateless Reset token was told to `c` only if `b`'s packet counts stood and `b` did not
  close. Two of those tests read more than the datagram: (1) a close of `b`'s own that no packet of the datagram caused (a TLS backlog, HTTP/3) made the marks move, and `c` was not
  told; (2) a `b` with no path for the datagram (another local address, or every path taken) never read it, yet a datagram `b` had kept from before counted as this one kept.
- **Mended**: `receive` returns whether its pipeline ended an open connection (`quictls::told_marks::shut_said`), and `c` is told unless `b` took or refused a packet of the
  datagram or began to drain by it (`told_token::took_none`); for a `b` with `theorem::shut_out`, its stash does not count (`told_token::left_due`, `units_g::dgram::passed_by`).
  `c` drains, as RFC 9000 §10.3.1 asks of a datagram that ends in its token.
- **Escape**: the gate was written over `b`'s state ("is `b` as before?") where the RFC speaks of the datagram ("cannot be decrypted"). `assembly::resets_answered` covered every
  such case, so no proof asked.
- **Class**: C6. A condition read off a state that stands for more than the event it is asked about.
- **Catch**: `own_reset::all_behind_heard`: a datagram of this shape is heard by `c` but for the units of `own_reset::left_at`, which name only what `b` did with this datagram. A
  gate that reads more of `b` again fails `lemma_behind_due`.
- **Statement**: `master::received_ok` through `reset_seen`.
- **Evidence**: the proof: with the old gate `lemma_behind_kept_none` and the `took_none` step of `lemma_behind_due` do not verify. No regression test: making `b` close without a
  packet in the datagram that bears the token needs a failing application or TLS backlog at that moment, which the test client cannot time (open with row reset-told-left).
