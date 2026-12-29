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
  `server::serve_first` serves it. In a turn it runs on the first pool's third part (`ahead_of`), which the two other timer units
  leave alone; in `Server::part`, on the pool that call draws and used to drop. A part without four new IDs puts the work off: a turn
  takes nothing (the datagram stays held, the backlog as it is), `part` sends nothing (what it queued goes out later).
- **Fix, so far** (WIP, runtime only): datagram, backlog step and `Server::part` (tests `a_validation_over_is_acted_on_before_*`,
  each failing without its call). No proof of a caller: `second_half` and `part_work` do not verify. No test draws the put-off.
- **To prove**:
  - Done: the part of the draw for the new unit (`drew_at` part 3, ordered by `part_ord` between the first timer and the work).
  - The put-off widens no excuse if proved as follows: when the first half served a timer, `spare_part` (`fresh_pool` over all
    ranges, `cids_drawn(.., 4)`) gives the third part fresh, so only a turn whose first half was starved (`late`) can be put off, and
    `waits::bad_draw` already has it. `turn_tied` must then let `src is Timer` stand for `late` as well as `pools_clash`.
  - `work_tied`, `unit_tied`, `timer_kept`, `half_two` are stated from the view after the first half and must admit the one unit
    before the work's; `cids_after(.., first pool)` already covers the IDs it issues. `serve_again`'s "known fresh if it is the
    slot served first" shortcut is over `vt.route`, so `work_rest` must be given the view after the new unit, with `spare_part`
    allowing third-part IDs.
  - `x_half_max` needs `x_aim`, `x_spare`, `x_timer` more; `lemma_two_fit` (the bound `X_TURN`) and `lemma_turn_asked`
    (`m_vn`, `m_timer`) one more unit.
  - `flushed`: the timer unit queues output, so its slot must be transmitted to in the same turn. The server takes it as the slot
    to transmit when the work touched none. That the work touches no other slot needs `on_datagram` to ensure that an
    `Existing(c)` datagram's slot is `c`, and the timer unit to leave that route (it issues IDs and retires none a client uses);
    neither is stated today.
  - `second_half` is best split: the unit ahead, then the present body over the view after it (`vp`). Its statements then hold from
    `vp`, and `timer_half`, `pump_less` and `half_two` are lifted over one `units_frame` step.
  - `rtts_step::dg_left` needs, beside this, the server's deadline no later than `master::waits_until` over a run.
- **Catch**: the tests above. `dg_left`'s third part is the obligation for the whole class, and it is open.
- **Statement**: `master::sent_allowed`, the clause on where a datagram goes.
