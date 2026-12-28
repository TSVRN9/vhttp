# cl-acts-lives: E5 of a life that its time alone ended

On top of phase-cl-actok. The rest of that task (cl-lift, cl-spent-ack, mm-pto-late, and the premise `acts_allowed`, now `acts_left`) is that branch's.

**Proved** (`gone_idle::gone_timed`): `master::gone_ok` over the whole acts, of a life whose datagrams came from one address and whose drop has no ground of
`gone_else` and is not `failed_shut`. `act_ok::act_left` asks `gone_ok` only of the others (`gone_idle::gone_excused`).

**How.** A drop with no other ground was made by a timer (`gone_lift::lemma_lift_from`). At that timer's unit the connection had waited: idle to `idle_end`, or
its handshake past its deadline (`gone_waited`). From there the life takes in nothing and calls no TLS (`over::lemma_over`), so what `idle_end` and the deadline
read does not move, and time only grows.

**Left.** Several addresses (row mm-rec-paths), a ground of `gone_else`, `failed_shut`, and the closing period (row e5-deadlines, (1) to (4)).

**Proof cost.** A `hide` in a lemma that unfolds little cost more than it saved (skill verus-proof-techniques, move 14). The step over the timer's own unit fit
only as a lemma of `unit_ok` and `world_ok`, without the run.

**Checked.** `shell` whole on seed 0 (max 6.9M, `used::lemma_idle_used`, not this branch's); `gone_idle`, `act_ok`, `assembly`, `critic::premises` on seeds 1 to 4
(max 4.4M); `cargo test --workspace` and `cargo check --all-targets`. Red as on phase-cl-actok, in code this branch does not change: rfc-quantity's digests and
the two `citations.py` gates (`quic` `rx_gone.rs`). Not run: ct-check (no exec change), seeds of the other crates, phase-srv-int's newer commits.
