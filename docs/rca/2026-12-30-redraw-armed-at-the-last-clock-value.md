# A redraw due at once was armed as none at the last clock value (2026-12-30)

- **Defect**: `Connection.redraw_at == u64::MAX` means that no redraw is armed. Where a draw is due at once, after a datagram or on the completing
  call, the connection armed `now`. At `now == u64::MAX` that armed nothing: a connection short of an ID had no timer for it, and
  `conn_paths::v_due` held of it. RFC 9000 §5.1.1: "An endpoint SHOULD ensure that its peer has a sufficient number of available and unused
  connection IDs." Read off the code while dropping the case, not shown by a run; the clock would have to reach its last value.
- **Mended**: `Connection::arm_due` arms `v_at_once(now)`, which is `now`, and `u64::MAX - 1` at the clock's last value. `v_due` and
  `redue::wait_over` say armed and due (`redraw_at < u64::MAX`), so a redraw that is due is one the queue's wait serves. A refused draw at the
  last value still saturates to none: its excuse is `redue::refused` and unheard since, and no later moment exists to retry at.
- **Escape**: every statement about the wait was guarded by `last_now < u64::MAX` (`redue::wait_over`, `turn_left`, `marked`, the premise's
  `short_duty`), so nothing was proved of that value, and the guard hid that the armed value and the sentinel were one.
- **Class**: a sentinel that is also a value of the thing it marks.
- **Catch**: `v_due` now says `redraw_at < u64::MAX`, so arming the sentinel where a draw is due does not verify (`rx_log` growth and
  completion keep `v_due`). The guards are gone: `redue::marked` holds at every view, `uses_rest::short_duty` names no clock.
- **Statement**: the premise `uses_rest::lives_asleep_rest` is narrower: `short_duty` no longer excludes the last clock value.
