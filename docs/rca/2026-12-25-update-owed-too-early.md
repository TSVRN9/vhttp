# The master owed an opening to a key update no client may send yet (rows e4-gen-tried, e4-old-phase-low)

Ghost only. `master::tries_gen` had a server try three generations of 1-RTT keys on every packet: the newest used `n`, `n + 1`, and `n - 1` for three PTOs. While
the receive keys of `n - 1` are held, `n + 1` has the same Key Phase bit, and our server reads that bit as `n - 1` on a number below the first of `n`, or while
no packet of `n` came. So `all_opened` refused our server for a packet of `n + 1` that comes before any of `n`, or with a lower number than all of them.

- **Lawful?** No client that keeps to RFC 9001 §6.1 sends it: it updates again only after an acknowledgment of a packet it sent under `n`, so one of those was
  opened here, with a lower number.
- **Fix**: `may_update(a, n, pn)` in `tries_gen` and in `heard_out::must_try`. What a client may send is still owed, and now proved of the server over the lives.
- **Escape**: the clause names generations and not numbers, though the RFC's rule for the client relates the two. Nobody had tried the proof against `key_sel`; the
  row for the low number read it as a missing case of `misplaced`, but the packet's place is not the reason, its keys are.
- **Class**: a duty on what a peer sends has to say which of it the peer may send. Skill theorem-clauses, "Three ways it says too much", has the question.
- **Catch**: `critic::drops::lemma_hasty_update_owed_rejects` (the old rule), `lemma_update_left_rejects` (a server that leaves an update the client may send).
- **Left**: how long the old keys are tried once a packet of the next generation came: row e4-gen-tried.
