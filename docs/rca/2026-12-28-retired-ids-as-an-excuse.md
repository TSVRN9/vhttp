# Any Retire Prior To excused a silent end (C6)

**Defect.** RFC 9000 §5.1.2 lets a client have its server retire connection IDs, and a server left with none to send with can say nothing more. `master::told_retire` took the request for the
lack: a server that went deaf, or forgot a connection at once, met the statement whenever the last packet it opened had `retire_prior_to` above 0, though a NEW_CONNECTION_ID frame
that asks this also brings an ID that it does not retire (§19.15). `gone_took` had the same excuse (`asks_retire`) for clients at one address, of whom it is never true. Our server did
neither: quic ends a connection for this only when another path took the IDs (§9.5). No code was changed.

**Escape.** quic said when it ends one in silence (`conn_stranded`: every ID used, no other path with one to share), but nowhere that this needs a second path, so the lift kept what the received
packet shows and dropped the rest. The width was seen and written down (row e4-end-wide), not refused by a critic.

**Class.** C6 (a statement that a bad server meets): an excuse that names what may lead to a lack, not the lack.

**Fix.** `conn_stranded` asks for two paths (`Paths::roams`): `cur_taken` finds the ID in use taken only by another path. quictls `call_over` and `ended_in` carry it, `shell::gone_told::lemma_roams_moved`
turns two paths into two addresses of the client's datagrams, and `end_known` asks `told_retire` with `moved_by`. `gone_else` and `gone_took` lost the excuse.

**Catch.** `critic::met::lemma_retired_at_home_rejects`: such a server is not `was_over` while its client had sent from one address, and is known to have ended once it had sent from two. `critic::gone::lemma_dropped_alive_rejects`
and `lemma_took_soon_rejects` no longer ask that the client had nothing retired.

**Statement.** `end_known`, `gone_known`, `gone_took`.

**Evidence.** Before the fix `end_told` held of any acts with `told_retire`, so `was_over` held of that history. Open: of a client that moved, that no ID was left is still not said (row e4-end-wide).
