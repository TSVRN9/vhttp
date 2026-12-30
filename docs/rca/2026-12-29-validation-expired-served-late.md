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
  quic, no statement changed). `Units::aim` names the slot the work is for (the datagram's route, else the backlog's head).
  - In a turn `server::unit_ahead` serves it on the first pool's third part (`ahead_of`), and only when it is not the slot the
    first half served: that one is served again by `serve_again`, as before. So the second half runs at most one timer unit,
    and `m_turn` and `X_TURN` hold no third one. `second_half` needs `x_half_max() + 2 * x_spare()`, which the first half leaves.
  - A third part without four new IDs puts the work off: nothing is taken, the datagram stays held and the backlog as it is.
    Only a turn whose first half served no slot can be put off (`lemma_ahead_fresh`).
  - `Server::part` serves it on the whole pool that call draws and used to drop. It goes on when that pool has no new IDs.
- **Fix** (tests `a_validation_over_is_acted_on_before_*`, `a_backlog_step_without_ids_is_put_off`,
  `a_timer_served_ahead_of_the_work_is_sent_in_its_turn`): datagram, backlog step and `Server::part`; `server::second_half`,
  `after_half`, `work_half` and `part_work` verify with the unit ahead in the run.
- **The excuse of a put-off turn**: `fair::turn_tied` lets `src is Timer` stand for `late` as well as for `pools_clash`. A turn
  is put off only when the third part has no four new IDs, which `waits::bad_draw` already counts (`starved` on the draw's first
  bytes), so no run is excused that was not. `pump_half` allows the one extra timer unit, on a due slot.
- **Left open**:
  - `Server::part` on a pool without four new IDs (two draws met) acts for the connection without its timer served. What it
    tells the connection cannot be put off.
  - `rtts_step::dg_left` needs, beside this, the server's deadline no later than `master::waits_until` over a run.
- **Catch**: the tests above. `dg_left`'s third part is the obligation for the whole class, and it is open.
- **Statement**: `master::sent_allowed`, the clause on where a datagram goes.

## Reported again, from the proof (2026-12-30, row `mm-late-answer`)

- **Report**: a connection takes a PATH_RESPONSE past its challenge's deadline, since a turn runs one due timer and then reads a
  datagram. Read from `road_late`'s premise, not run.
- **Finding**: the server does not: this RCA's fix stands, and `theorem::run_ok` carries it (`wake::worked_run`). The premise is
  there because a proof is missing, not because a run reaches it (none was found; that none exists is the open fact in the row).
- **Escape**: the module that states the premise gave a cause of the server's (its head comment) that `run_ok` rules out. Class C9's
  sibling in the docs: two places with two notions of what the turn does. The comment and the row now say what is proved and what is not.
