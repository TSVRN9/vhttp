# A failing path validation could be slept through, and one that nobody answered excused too much (C6)

Two faults of the statement (`crates/shell/src/master/progress.rs`), found by reading at 47b03bd89. The server had neither.

**Defect 1, the wake-up.** RFC 9000 §9.3.2: "an endpoint MUST revert to using the last validated peer address when validation of a new peer address fails", and §8.2.4 has it fail by a timer. `master::due_at` lists what a
connection may wait for with its client silent, and did not list that timer. So a server whose client moved to an address, or seemed to, and fell silent could sleep past the end of the validation, if no probe, loss, ACK or idle
timeout was due sooner: a probe is not while the amplification limit has no room at the new address, or once the challenge's packet was given up as lost. `current_path` goes back by the clock and refuses what is sent to the new address afterwards; nothing asked the server to wake and send to the old one.

**Defect 2, the excuse.** `master::given_up(x)` held of a validated address once one challenge to it was out of time, unless the client was heard from there *after* that time. A client that left `x` (which gets `x` challenged, §9.3.3), came back at
once, asked for something and waited, said nothing after that time. With `x` its one validated address `no_path` held, and with `no_path` the connection owes nothing and may be dropped (`debt`, `gone_ok`): the request could go unanswered.

**What the server does.** Right in both. `Connection::next_timeout` covers the expiry of every challenge sent, of a validated path or not (`v_timers_cover`), and the shell's wait ends by it (`settled::wakes`, proved at every wait). When it passes on the path in use, `fail_paths` goes
back, or closes if there is nowhere to go; on a validated path that carries 1200 bytes it only forgets the challenge. No change to the server.

**Escape.** 2026-12-26-validation-that-never-fails.md mended this very timer in the server and looked for a clause that has the validation fail; it stopped at quic's (`timers_cover`, `expire_paths`) and did not ask which clause of `master` refuses a server without it.
2026-12-26-come-back-and-given-up.md found the same client, back at `x`, wrongly judged by `current_path`, mended that, and in its sweep left `no_path` as it was, "a permission". A permission that also cancels duties is an excuse, and has to be as narrow as one.

**Class.** C6: a deadline that one clause reads (`current_path`) and the list of deadlines (`due_at`) does not have; and an excuse whose reason ("the client is gone") the acts refute.

**Fix.**
- `fails_at`, an arm of `due_at`: the path in use is not validated, or was not found to carry 1200 bytes, and the last challenge there has no answer. It is due at `fails_by`: three PTOs of the slowest path the server knows (`kept_for` with `long`), as they are now, or `waits_until`, if that is later. The latest reading, since the clause says by when the server must have acted.
- `given_up`: not if the client was at the address since the challenge (`is_at`: the newest 1-RTT packet, no probe, came from there, which is how §9.3 says where a client is). A packet that was overtaken on its way does not count: a client that left has often one of them behind it. A path that failed the check for 1200 bytes stays given up whatever the client sends (`path_failed`).

**Catch.** `critic::failing`: `lemma_failing_overslept_rejects` and `lemma_client_there_rejects` (which also shows that the old clause excused that server). What stays lawful: `lemma_fails_once` (one time, not before `waits_until`), `lemma_sound_path_waits`, `lemma_left_is_given_up`. `lemma_no_wider`: whatever `given_up` takes now it took before.

**Sweep.** The times in the clauses of progress.rs, against `due_at`: `end_at`, `idle_at`, `pto_at`, `lost_at`, the ACK's and now `waits_until` are in it. `hs_deadline` is not, and need not be: no RFC asks for that deadline (`gone_ok` allows it).
The keys kept for three PTOs (`tries_gen`) are a permission to drop. The other excuses in `debt` (`ending`, `lapsed`) are not of a path.

**Not closed.** Row mm-fails-lift: over the lives the new arm is not proved of our server, as nothing of a client that moved is; a connection that left the path and came back while the challenge was out has no such time; and `came_from` still speaks for a path that was found too small.
