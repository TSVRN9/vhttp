# The idle timeout runs away from a silent client (C6; found twice)

cl-falsify found it too, a day before, and mended it as proposed below: docs/rca/2026-12-26-idle-timeout-that-never-comes.md (row mm-idle-endless), path validation in docs/rca/2026-12-26-validation-that-never-fails.md. The lemma and the test named here
asserted the fault and are gone.

**Defect.** RFC 9000 §10.1 has an idle timeout of at least three times the current PTO. Ours takes the PTO with its backoff (`Connection::pto`, `effective_idle_us`), and so does the statement (`idle_end`, `idle_at(.., true)`). A client that
completes the handshake and vanishes leaves HANDSHAKE_DONE, or a response, without its ACK. Each probe doubles the PTO. The nth expires `PTO * (2^n - 1)` after the client was last heard of, the idle timeout `3 * PTO * 2^n` after it: never before the
next probe. The connection keeps its slot until the clock ends. Clients that do so with every slot (MAX_CONNS) shut the server to all others; each needs an address that can receive, and one handshake.
RFC 9002 §6.2.1 says otherwise: "The total length of time over which consecutive PTOs expire is limited by the idle timeout."

**Escape.** Each layer was held to "at least three times the current PTO", a lower bound. The upper bound (`woken_by`, MM-170, MM-180) was then written from the code's own formula. MM-170 was right that a wait may be longer than three plain PTOs; nobody asked
whether the longer one ever ends. The sentence of RFC 9002 above was in no citation. MM-165 closed the same hole for a server that has no idle timeout, by its parameter alone.

**Class.** C6: a deadline that grows with what it waits for. A bound on a time is a bound only if nothing that goes on while one waits can move it.

**Fix.** Made on phase-cl-falsify; not made here, since it lowers the bound that `gone_waited` proves (a server lets go no sooner than `idle_end`), and that is an `ensures`. The proposal: three times the longest PTO *without* backoff, `3 * rtt_base`, in `idle_term`, `v_idle_term` and
`idle_end`; `idle_at(.., true)` as `idle_at(.., false)` with `kept_for`'s longest path. Two probe timeouts, at `PTO` and `3 * PTO`, still fit ("multiple probes to be sent and lost", §10.1), and a timeout above that is not touched. With `max_idle_timeout` at 30 s or more, no
connection with a PTO under 10 s is dropped sooner than the timeout that it was told.

**Catch.** `critic::slept::lemma_silence_without_end` (the statement lets the wait and refuses to let go, for any number of probes), `crates/quic/tests/vanished_client.rs` (ours, a day later). Other deadlines that read the backoff: the closing and
draining periods, path validation (`waits_until`, `expiry`): each is fixed when it starts, in the statement; in quic `expiry` reads `pto_spec` with its backoff, which row audit-silent-client has too.

**Statement.** None refuses it: row audit-silent-client.
