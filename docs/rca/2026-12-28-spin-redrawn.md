# One connection ID could see two spin bits, and the statement read none (C6)

**Defect.** RFC 9000 §17.4: an endpoint that disables the spin bit, as we do, is RECOMMENDED to set it to a random value per packet or per connection ID, and MUST disable it for some IDs or paths. The server drew one bit for the
connection and drew it again when the handshake completed and when the active path's ID was retired: a probed path, with its own ID, could see the bit change under one ID. And `master` read no spin bit at all, so a server that
reflected the client's met it.

**Escape.** Row dq-spin asked only that the bit not follow the peer's, and was closed by saying which draw it was (`conn_spin_by`): a clause about the connection, with nothing about an ID, and nothing lifted to a life.

**Class.** C6 (a statement that a bad server meets).

**Fix.** The bit is drawn once, at `accept`, and a packet's is `spin_for(bit, dcid)`; `log_spun` (every 1-RTT packet ever sent) is part of `wf` and of the transmit step; `master::dgrams_spun` is a conjunct of `accounts_proved`.

**Catch.** `critic::asked::lemma_reflected_spin_rejects`; `lemma_ids_spin_apart` accepts a bit that differs between IDs.

**Statement.** `accounts_proved`'s `dgrams_spun`, proved of the server's own lives.

**Evidence.** `lemma_any_spin` verified before the change: a packet with the other bit passed every clause.

# Also: the small path was only excused (C6)

`master::too_small` (a path that carries no 1200 bytes) let duties lapse and asked nothing of what is sent there (RFC 9000 §14.2 "MUST immediately cease sending QUIC packets"). `sent_allowed` now asks it (`found_small`,
`spares_small`; `critic::asked::lemma_small_path_ping_rejects`). That our lives meet it is not proved: row rt4-small-path.
