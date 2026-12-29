# A validation deadline that passed is acted on a turn late

- **Defect** (open, row `mm-path-late-expiry`): quic abandons an expired path validation only in `Connection::on_timeout`
  (`conn/timers.rs`, `fail_paths`). A turn of the shell serves at most one due timer, then a datagram. With two connections due, the
  other may take the datagram and transmit first, on a path whose deadline has passed, where `master::current_path` has already
  reverted (RFC 9000 §9.3.2). The delay ends with that connection's timer. Found by reading; no run shows it.
- **Escape**: `master::sent_allowed` is not proved of runs (`assembly::unproved`, row `mm-path-act`), and the tests of path expiry
  drive one connection and call `on_timeout` at its deadline (`crates/quic/tests/path_given_up.rs`), as if a timer were never late.
- **Class**: C9 (two layers with two notions of one fact: when the validation has failed).
- **Catch**: none yet. `rtts_step::dg_left`'s third part is the obligation that fails on it, and it is open.
- **Statement**: `master::sent_allowed`, the clause on where a datagram goes.
- **Evidence**: none yet.
