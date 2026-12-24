# Clauses of the master statement, second pass: lawful servers refused, bad ones let through (C6)

The rest of the audit of `master.rs` (cl-witness2), read both ways: as someone with a bad server to pass, and as someone whose lawful server
it refuses. All ghost. The first five were found the second way, and ours is, or can be, such a server: `received_ok`, `asleep_ok` and
`life_ok` could not have been proved of it.

- **Refused though lawful**
  1. `all_opened`, `errors_seen` (MM-110): a packet was owed an opening though its connection ID was retired, or was not the one its datagram
     begins with (RFC 9000 §12.2 has the receiver ignore it). `addressed`.
  2. `due_at` (found by cl-owes too: its MM-100, whose `ack_room` stands here): the wake for an acknowledgement stood while the amplification limit held the datagram back (RFC 9000 §8.1).
  3. `reset_seen` (MM-112): a datagram that some other connection opened a packet of was still to be compared with reset tokens
     (RFC 9000 §10.3.1 lets the server skip that). `opened_by_one`.
  4. `tokens_ok` (MM-116): it asked that HMAC never collides. The change is phase-cl-quicens2's, which also says that no ID is given twice.
  5. `opens_conn` (MM-119): a late copy of a client's first Initial was to begin a second connection, or have a Retry, though the server
     still knew whose it was. `remembered`.
- **Let through though bad**
  1. `owes_streams` (MM-113): one request left open held back all credit for new streams. `opened_up_to`.
  2. `Duty::NewId` (MM-114): the same connection ID sent again counted as progress. `seqs_issued(..).len()`.
  3. `takes_from`, `drop_ok` (MM-115): addresses the server had forgotten still filled its table, so it could pass over a client that moved.
  4. `id_made_at` (MM-117): the offset recorded for a connection ID was compared and never tied to the ID, so `rand_apart` asked nothing.
  5. the first act (MM-118): a server asked to stop could go on taking connections. A comment said it could not.
  6. `params_ok` (MM-120): a server that permits no request stream met every clause (RFC 9114 §6.1).
  7. `retry_first` (MM-121): two Retries of one turn, or a Retry and a new connection, could give one ID. `retry_once`.

- **Escape**: a clause that is not proved yet is read by nobody but its author, and the accepted histories (`critic/get`) are one client that
  does nothing unusual. So a clause too strict for a late, reordered or misaddressed packet shows only when someone tries the proof.
- **Catch**: a lemma per item in `crates/shell/src/critic`, `*_rejects` for the bad and `*_unowed` for the lawful; and the skill
  theorem-clauses now asks of each duty what a lawful server does with a packet that is late, twice there, or for another.
- **Evidence**: the premises of each lemma are met by a history that the clause as it was accepts, or refuses.
