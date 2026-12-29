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
  each failing without its call). `second_half` and `part_work` do not verify. No test draws the put-off.
- **Proved since**:
  - `Units::on_timer_of`: the slot keeps every route it had, when none of its CID updates waited (`routes::lemma_timer_route`,
    `quictls::cids::lemma_routes_grew`: the client's first ID stays in use as it was, so `retire` now ensures `first_same`).
  - `Units::on_datagram`: no connection but the one the route names is touched, and Version Negotiation touches none.
  - `Units::aim`: its budget is `x_spare`, which a caller can meet (`x_aim` of a table the server cannot bound is gone).
  - `server::serve_first` and `lemma_ahead_ran` (the unit in the turn's run, from `drew_at` part 3); `lemma_ahead_fresh`: after a
    first half that served a slot, the third part is fresh, so only a turn whose first half served none is put off.
- **To prove** (`second_half` and `part_work` still do not verify):
  - Run the unit ahead only when `aimed != served`, and then skip `serve_again`, so that the second half runs at most one timer
    unit: `m_turn` and `X_TURN` then need no third unit. The slot run ahead is handed to the transmit when the work touched none
    and `Units::holds` it. `aim`'s `m_vn` (a Version Negotiation datagram) is not yet in `half_two`'s memory sum.
  - `second_half` requires `x_half_max() + 2 * x_spare() + x_timer(n_max())` (the unit ahead on top of today's), which
    `first_half`, `lemma_half_left` and `lemma_two_fit` must then give.
  - `work_rest` runs from the view after the unit ahead (`vp`), with `spare_part` admitting third-part IDs; `timer_half`,
    `pump_less` and `half_two` are lifted over that one `units_frame` step.
  - `turn_tied` must let `src is Timer` stand for `late` as well as `pools_clash`.
  - `part_work`: its draw has no first timer unit, so the run moves over part 0 first; `lemma_part_runs` takes the extra unit.
  - `rtts_step::dg_left` needs, beside this, the server's deadline no later than `master::waits_until` over a run.
- **Catch**: the tests above. `dg_left`'s third part is the obligation for the whole class, and it is open.
- **Statement**: `master::sent_allowed`, the clause on where a datagram goes.
