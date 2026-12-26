# A datagram no packet of which opens took a connection's address slot for good (cl-slotfix, 2026-12-24)

- **Defect**: `UnitsG::deliver` (crates/shell/src/units_g/dgram.rs) set `g.addrs[p] = Some(from)` after every `receive`, whether or not a
  packet of the datagram opened, and nothing clears a slot. A connection has `MAX_PATHS` = 4. So three datagrams of a few bytes with the
  connection's ID (it is in the clear in every short header) from three made-up addresses filled the table, and when the client's address
  changed, `path_for` found no slot and every datagram of it was dropped (RFC 9000 §9 has the server follow it). No key was needed; the rows
  aud-s6 and sc-cf-path-evict speak only of copies of authentic packets.
- **Found**: by cl-witness2, by reading, against `received_ok` (`takes_from` counts the addresses packets *opened* from).
- **Escape**: quic had the rule: a path is added only by a packet that passes the gate, and `Connection::arrive` says why ("a garbage or replayed
  datagram from a spoofed address must not take one"). The shell keeps a second table for the same paths, and the only fact that tied the two
  was `qs_paths(q).subset_of(addrs.dom())`: enough to send, silent on a slot without a path. `path_of` said what the code did ("a free one now recorded"), so the theorem
  agreed with the bug. The subset also hid that `qs_paths` counted the path of the datagram kept for its 1-RTT keys (D13), which any datagram got while CRYPTO waited unread.
- **Class**: C6, a state that no statement covers: a bound resource held for a peer that proved nothing.
- **Fix**: quictls keeps a datagram for its keys only if it came on a path quic has (`stash_after`), so a datagram that opened nothing holds nothing there. The shell asks
  `QuicServerApi::has_path` after `receive` and holds the address only if quic has the path (`record`). One call in constant time: `x_q(0)` more in `x_dgram_fixed`, still O(d + log n).
- **Catch**: an equality in place of the subset. `slot_on_paths`: the addresses held are those of the connection's paths, each one and no other (`UnitsG`'s
  invariant, `slot_base`). `path_of` says so of each datagram; `slots_on_paths` says it, and that no two addresses are the same, at every view of every run
  (`lemma_slots_on_paths`, a conjunct of `datagrams_ok`, which `host::served` states of the program). A slot recorded for any other reason, in any call, does not verify.
  That quic takes no path for a datagram that opened nothing is its own step's clause (`gate_kept` in `conn_frames_judged`, open connections):
  `critic::lemma_unopened_path_rejects`. What is not yet said over a run, or of a closing connection: row cl-path-opened (closed since: shell `opened_from.rs`).
- **The other way round**: quic forgets no path (`conn_paths_within` now ensures it of a datagram, `conn_paths_kept` of the rest), so there is no slot to free. If eviction is
  wired in (sc-cf-path-evict), the same equality forces the shell to free the slot with the path.
- **Evidence**: crates/shell/tests/respond_g.rs `unopened_datagrams_take_no_address` counts the slots; with the old record put back it fails at the first made-up address (`[1, 2]`, not `[1]`).
  `slot_paths::lemma_unopened_slot_rejects`: `path_of` refuses the old step.

## What else the call keeps for a datagram that opened nothing

| Kept | Verdict |
|---|---|
| The address slot; the datagram itself, for its 1-RTT keys (D13), with its path | fixed here |
| It *cleared* the datagram kept before it (`stash_after`: the last one counted) | fixed (cl-r9): the one kept gives way only to a datagram that brought handshake bytes further than any before (`crypto_stood`), or goes when the handshake waits no more. `qsg/stash.rs`, `lemma_unopened_leaves`: a datagram none of whose packets opened leaves it. No MUST was broken: the client sends again, RFC 9001 §5.7 only allows buffering |
| The count of packets that failed to open (`failed_lh`) | owed: RFC 9001 §6.6 |
| Its bytes in a known path's amplification count | owed: RFC 9000 §8.1 counts datagrams whose packets are all discarded. On an unknown path nothing is counted, and nothing is sent there |
| While the connection is closing, on a known path: its bytes in the closing budget, and that a close is owed in reply | RFC 9000 §10.2.1: a closing connection processes no packet and may answer each with its close, within three times what came |
| The clock | the server's own, monotone |
| The idle timer, the packet numbers, the ACKs owed, challenges, connection IDs | untouched: only a packet processed moves them |
