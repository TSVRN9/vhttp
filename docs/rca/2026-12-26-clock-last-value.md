# At the clock's last value a due timer stayed due (cl-soon, 2026-12-26)

- **Defect**: fixed; in the server. `host::micros` held the clock at 2^64 - 1 microseconds, and no deadline can be set past that. A timer due then is due for ever, and every turn serves one again.
- **Effect**: none that anyone would see: the clock gets there after 584,000 years, or by a broken clock of the host.
- **Escape**: known and written down each time (`wake::woke_ok`, `waits::no_wait_over`, `moves::theorem_moves`) as an exemption or a premise. The master's clause has no such exemption, so the lift could not meet it.
- **Class**: C35 A WAIT WITHOUT A BOUND, at the end of a counter's range.
- **Fix**: the clock is held at 2^64 - 2. `Io::clock` ensures it, and `master::clock_ok` says of every read that it is below the last value.
- **Catch**: `theorem_moves` has no premise about the clock (`lemma_clock_ends`), so a clock that reads the last value does not verify.
- **Evidence**: the proof. No test sets the host's clock there.
