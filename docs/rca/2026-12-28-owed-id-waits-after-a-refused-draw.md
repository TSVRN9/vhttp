# A connection ID still owed after a refused draw waited for a timer nothing set (2026-12-28)

- **Defect**: `issue_cids` runs when the handshake completes, on each RETIRE_CONNECTION_ID and on a timer. A draw refused there (a repeated ID or token)
  left the connection short of IDs, and no timer was set for the retry: a later datagram drew nothing, so the client could stay short until some other
  timer happened to fire. RFC 9000 §5.1.1: "An endpoint SHOULD ensure that its peer has a sufficient number of available and unused connection IDs."
  Read off the code (cl-retire's note), not shown by a run.
- **Mended**: `Connection.redraw_at` is a timer: due at once, armed at the end of `on_datagram` and of the completing call while IDs are short
  (`arm_redraw`); `issue_cids` clears it and, where IDs are still short, arms it `REDRAW_WAIT` (1 ms) later. So a short open connection always has
  one armed (`conn_paths::v_armed`), and draws that keep repeating cost one call a wait. The shell serves a due timer after the datagram, in the
  same turn (`server::serve_again`).
- **The first mend, not kept**: the timer cleared it and waited for the next datagram, and the proof was to show that a draw had then repeated
  (`id_draw_repeated`). That cannot be shown where the two pools of one turn's draw held equal bytes, which the excuse does not cover.
- **Escape**: the excuse `id_draw_repeated` ends when the client is next heard from, and no statement asked for a draw then: `master::lifted` leaves
  `Duty::NewId` out, so nothing made the owed ID a proof obligation.
- **Class**: a retry that waits for an event nothing schedules.
- **Catch**: `shell::redrawn::lemma_armed`: at every view of every run, every open connection short of an ID has its redraw armed. Without the
  arm after a datagram or a refused draw, a call's `v_armed_kept` does not verify.
- **Statement**: unchanged. The premise `uses_rest::lives_asleep_rest` is narrower: it no longer asks `NewId` of a connection that is not queued,
  has room to send and has no redraw armed (`uses_rest::unarmed_duty`, `lemma_unarmed`), which by `lemma_armed` is every one that holds what it
  wants. It still asks it while a redraw is armed, that is, between a refused draw and the retry that succeeds, and of a queued connection.
