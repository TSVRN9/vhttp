# The path left behind kept a mark that let its window grow (cl-recpaths3, 2026-12-29)

- **Defect**: the application-limited mark (RFC 9002 §7.8) is set by a poll that sends nothing, on the active path only. A path the client had moved away from kept the mark it had when it was left; if that said the window was full, the
  ACK of a PATH_CHALLENGE sent to it afterwards (RFC 9000 §9.3.3) grew its window, after ACKs had emptied it and with nothing to fill it. §7.8: the window "SHOULD NOT be increased in either slow start or congestion avoidance".
- **Escape**: `conn_limited` states the mark right of the active path alone. `master::grows_met`, which reads every path's, was proved only for a client that stays, which has one path.
  Found proving it for a client that moves: at such a grow there is no moment the window was found full to show.
- **Class**: C6, a contract that says what the code does and not what the RFC asks, unseen because the clause that reads it was proved for one path only.
- **Fix**: the poll that marks the active path's window marks every other path underutilized (`Connection::mark_limited_b`, `RecSpaces::lapse_b`; recovery's step `LdAct::Lapse`).
- **Statement**: a SHOULD; `master::grows_met` (clause B8) refuses the history.
- **Catch**: proof. `master::grows_met` over a moved client's life.
- **Evidence**: a `Counted` with `grow` on a path left, after the last `Limited` step of it, with no `window_full` moment since the packet was sent.
- **Sweep**: the other flag kept for the active path alone: none; `rec_limited` is what `conn_limited` states.
