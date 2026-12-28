# A draw with no fresh ID dropped a connection's datagram before it was counted

**Defect.** `units_g::dgram::existing` drew the connection IDs that a `receive` may issue before it called quic, and when no fresh ones were left
(`draw` false: more than `DRAW_K` candidates of the pool repeat or are in the table) it returned through `unserved`. The datagram named the
connection and came on one of its paths, but quic never saw it, so the path counted no byte of it. RFC 9000 §8.1: "servers MUST count all of the
payload bytes received in datagrams that are uniquely attributed to a single connection". Its packets were lost too, so the client had to send them
again (row owes-uncounted).

**Fix.** The connection needs no fresh ID to take a datagram, only to issue one. When the draw fails, the pool's ID ranges are overwritten with the
first ID the connection itself issued (`units_g::draw::lend`, `ConnApi::first_cid`), and the datagram goes through `receive` as any other. quic's
`LocalCids::issue` refuses an ID it ever issued and leaves its state as it was, so the connection issues nothing this once, and counts, reads and
answers the datagram. `quictls::cids::lemma_receive_own` proves that such a receive issues no ID, `theorem::rnd_taken` says which pool the unit had,
and `Unit::Dropped` is left to a client's first packet (`Route::NewInitial`), where a connection cannot begin without a fresh ID and which is
attributed to none.

**Escape.** The drop was stated, and excused: `Unit::Dropped` was a unit of its own, and the master statement passes over a datagram of an unlucky
turn (`unlucky_turn`). The excuse was read as "its packets may be lost", which UDP allows, and nobody asked what else hangs on the datagram. The
proof had only the upper bound of what a path counts (`amps::path_counts`: at most what came), which a server that counts nothing meets.

**Class.** C6, the contract repeated the code's own guard (`Unit::Dropped` was whatever `draw` refused) where a MUST has no such exception: the whole unit
was given up for want of something that only an optional part of it uses, and the give-up skipped an accounting duty.

**Catch.** The unit relation: `unit_step` has `Unit::Dropped` of a datagram only where `route_spec(..) is NewInitial`, so a path of `datagram` that
drops one for a connection there has no unit to be, and `UnitsApi::on_datagram` does not verify. The lent pool is in the relation as well
(`dgram_pool`), so what the server may do in a starved turn is exact, not free.

**Statement.** None of `master`'s clauses refuses the old history: `received_ok` passes over every datagram of an unlucky turn, and the lower bound on
what a path counts is not stated of it (docs/areas/cl-shake.md). Row
unlucky-too-wide has what is left to do: the excuse is now wider than the server needs.

**Evidence.** Test `a_starved_draw_drops_no_datagram_of_a_connection` (crates/shell/tests/respond_g.rs): every byte drawn in the turns that take the client's
Finished and its request is the same. Run on commit 82a539a0c, before the fix, it fails, as the handshake never ends; with it the request is answered.

**The class elsewhere.** The other units that draw were read. `Pump` and the timer's unit need the draw too, and when it fails they leave the work where it
was and the next turn does it: nothing received is lost. A datagram from an address that no path has room for (`path_for` is `None`) is dropped
uncounted still: it is on no path, so there is nothing to count it on, but `bytes_from` counts it (row owes-pathless).
