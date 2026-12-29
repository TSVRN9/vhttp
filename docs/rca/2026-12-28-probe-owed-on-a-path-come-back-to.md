# A path come back to was never probed at 1200 bytes (C6)

**Defect.** RFC 9000 §8.2.1: "the endpoint MUST perform a second path validation by sending a PATH_CHALLENGE frame in a datagram of at least 1200
bytes". quic starts that second validation when the answer comes (`on_path_response`, two of a datagram's four challenge draws) or when a packet
comes on the active path (`Connection::migrate`'s first branch). A path validated while both draws were spent waited for "the next packet on the
path". If that packet was the one that moved the connection back there, or came while another path was active (late, reordered), the path was
not active when it was taken in: the move challenged it only if `Unvalidated`. The probe then went only if the client sent again.

**Escape.** `conn_probes_kept` says only that a path goes unprobed with both draws spent. What happens "with the next packet on the path" was in its
comment alone. `master::owes_wide` asks for the probe, but no proof of the lives met it (rows owes-lift, moves-lift: "the second challenge").

**Class.** C6 (a promise in a comment that no `ensures` keeps): "owed later" with no statement of when.

**Fix.** `Connection::ask_moved` challenges the path moved to if it is `Unvalidated` or owes its second validation (`Paths::needs_mtu_probe`). The
move's own two draws suffice: the old path takes one, and the new one the other, which a validated path did not use before.

**The timer's case.** The same state is reached without any datagram: the active path fails its validation and the timer has the server fall
back (`fall_back`) to a path validated without its probe. The timer started no challenge (`conn_paths_kept` in `on_timeout`'s ensures said so), and
the client need not send again. **Fix.** The last step of a timeout (`Connection::timeout_probe`): when the fall back moved an open connection to
a path that owes its second validation, it starts it, from the first challenge slice of the timer's draw. The relation of the step
(`conn_paths_timer` in place of `conn_paths_kept`) allows that one challenge and no other: on the path moved to, only when it moved. Above, a timer's
challenge has its place in the first pool of the turn's draw (shell `challenged.rs`, `spot_of`), which `master::pool_spot` already held.

**Catch.** `quic/tests/path_given_up.rs`, `a_path_come_back_to_gets_its_second_probe` (failed before the fix: no challenge to path 3 after the
client's packet from there), and `a_path_gone_back_to_gets_its_second_probe` for the timer's case (failed before its fix: the last challenge to
path 3 was the short one); for the class, the invariant of `owes_wide` over the run (not there yet).

**Statement.** `master::owes_wide` in `Duty::Challenge` (docs/rca/2026-12-27-second-validation-unstated.md).
