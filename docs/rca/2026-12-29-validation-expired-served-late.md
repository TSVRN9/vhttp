# A validation deadline that passed is acted on a turn late

- **Defect** (open, row `mm-path-late-expiry`): quic abandons an expired path validation only in `Connection::on_timeout`
  (`conn/timers.rs`, `fail_paths`). A turn serves one due timer (slot `at`, else the earliest), then does its work. With two connections
  due, the work's connection takes the datagram (or backlog step) on a path whose deadline has passed, where `master::current_path` has
  reverted (RFC 9000 §9.3.2).
- **Run** (`crates/shell/tests/respond_g.rs`, `a_validation_over_is_acted_on_before_the_datagram`): the client moves from `a` to `b`, is
  challenged, and answers after the deadline while another connection's probe is also due. The answer was taken before the expiry, so
  the path stayed validated and in use, and the ACK and a PING went to `b`. The statement has the connection on `a`: a PATH_RESPONSE is
  probing and does not move it (§9.3).
- **Not the send alone**: the turn already serves the work's connection's due timer before its transmit (`work_rest`, `serve_again`), so
  a datagram that leaves the path table as it was is answered on the reverted path. What goes wrong is what the server reads first.
- **Escape**: `master::sent_allowed` is not proved of runs (`assembly::unproved`, row `mm-path-act`), and the tests of path expiry
  drive one connection and call `on_timeout` at its deadline (`crates/quic/tests/path_given_up.rs`), as if a timer were never late.
- **Class**: C9 (two layers with two notions of one fact: when the validation has failed). The class is any call that reads or writes for
  a connection whose own timer is due and not served: the datagram, the backlog step, the transmit, and `Server::part`.
- **Design**: the server serves the connection's due timer before it acts for it, as an ordinary `Unit::Timer` (no new behaviour in
  quic, no statement changed). `Units::aim` names the slot the work is for (the datagram's route, else the backlog's head), and
  `server::serve_first` serves it from the first pool's second part, the one `serve_again` uses; only one of the two can be needed.
- **Fix, so far** (WIP, runtime only): datagram and backlog step. Not done:
  - `second_half` does not verify with the call: `work_tied`, `unit_tied`, `timer_kept` and `half_two` are stated from the view after
    the first half, and must admit one timer unit on the aimed slot before the unit; `x_half_max` and `X_TURN` need `x_aim`, `x_spare`
    and `x_timer` more.
  - A part that is not fresh (the draw's bytes collide with the table's IDs) has `serve_first` skip the timer and the work go on. The
    work must be put off then, as for a starved draw, or the statement is false of that draw.
  - `Server::part` (a stopping server) transmits without serving the timer. By reading, not run: its CONNECTION_CLOSE can go to the
    failed path. `part_seen` draws a pool and drops it; it is the one to use.
  - `rtts_step::dg_left` is not discharged. Beside the above it needs the server's deadline to be no later than
    `master::waits_until` over a run.
- **Catch**: the test above, for the datagram. `dg_left`'s third part is the obligation for the whole class, and it is open.
- **Statement**: `master::sent_allowed`, the clause on where a datagram goes.
