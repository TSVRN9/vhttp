# accept_kp opened the Initial twice

Defect: `H3sKpApi::accept_kp` called `accept` and then re-opened the same datagram (`count_accept_failed`) only to
count its authentication failures: a second decryption and 112,736 more bytes allocated per accept.

Escape: the cost bounds are upper bounds with room for a second opening, so the proofs allow it. The allocation
budget in `crates/quictls/tests/tp_cost_g.rs` (tp_bytewise) caught it, but only at merge: `quick.sh CRATE` and
`vcache quick` run Verus only.

Class: work repeated to obtain a by-product of an earlier step. Catch: `tp_bytewise` (accept's allocations), run by
the merge gates; an implementer whose change touches a call path runs that crate's tests before hand-back.

Fix: `accept_conn` opens once through `open_accept`, which returns the packets and `accept_failed`.
