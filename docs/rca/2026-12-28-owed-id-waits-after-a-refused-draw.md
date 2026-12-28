# A connection ID still owed after a refused draw waited for a timer nothing set (2026-12-28)

- **Defect**: `issue_cids` runs when the handshake completes, on each RETIRE_CONNECTION_ID and on a timer. A draw refused there (a repeated ID or token)
  left the connection short of IDs, and no timer was set for the retry: a later datagram drew nothing, so the client could stay short until some other
  timer happened to fire. RFC 9000 §5.1.1: "An endpoint SHOULD ensure that its peer has a sufficient number of available and unused connection IDs."
  Read off the code (cl-retire's note), not shown by a run.
- **Mended**: `Connection.redraw_at` is a timer due at once, armed at the end of `on_datagram` while IDs are short (`arm_redraw`) and cleared by
  `issue_cids`. The shell serves the slot's due timer after the datagram, in the same turn (`server::serve_again`). Draws that keep repeating do not spin:
  the timer's run clears it, and only the next datagram arms it again.
- **Escape**: the excuse `id_draw_repeated` ends when the client is next heard from, and no statement asked for a draw then: `master::lifted` leaves
  `Duty::NewId` out, so nothing made the owed ID a proof obligation.
- **Class**: a retry that waits for an event nothing schedules.
- **Catch**: `conn_step_on_datagram`'s clause `v_wants_id(new) ==> new.redraw_at == new.v_now_spec()`: without the arm, `on_datagram` does not verify.
  It does not yet say the ID is then issued or the draw repeated, nor that the shell serves the timer: that is `Duty::NewId` in `master::lifted`, open
  (docs/areas/cl-newid.md).
- **Statement**: none yet; row owes-lift, item (3).
