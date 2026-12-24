# A path validated below 1200 bytes and never probed again

Defect: RFC 9000 §8.2.1: a path validated by a challenge in a datagram smaller than 1200 bytes "MUST" be validated a
second time at 1200. `on_path_response` started that second challenge only while the datagram had used fewer than two of
its four challenge draws (the last two are kept for a migration's §9.3.3 challenges). A datagram that answers three
such challenges validates three paths and probes two. The third had no later trigger: `reprobe_failed` acts only on a
path whose probe failed, and only off the active path. It stayed validated, with its MTU never confirmed.

Escape: the ensures of `on_path_response` bounds the draws used and says nothing of the probe it leaves out. The rule was
cited at `Paths::needs_mtu_probe`, which computes whether a probe is due; that a due probe is ever sent was in no
statement. The tests validate one path a datagram.

Class: C7 (a required action missing), behind a citation at the test of a condition rather than at the action.

Catch: a proof obligation. `after_one_rtt` ensures that on the active path a due probe (`mtu_due`) is owed after the
packet, when one of the two draws a packet's probes may use is left. The off-path case stays with `migrate` and `reprobe_failed`.

Evidence: `third_path_gets_its_1200_byte_probe` (crates/quic/tests/h3_server_g.rs) fails without the fix with "path 3
was not probed again".
