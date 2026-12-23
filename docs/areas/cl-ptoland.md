# Landing the transport's histories with the received half (cl-ptoland)

One branch out of phase-cl-ptojoin (5ff88e86f) and the second part of cl-received (0512791f6). docs/areas/cl-ptojoin.md and cl-received.md
hold, and what each leaves open is still open; this join closes and opens nothing.

| Where the two met | What holds now |
|---|---|
| `lives_told` (shell/outs.rs) | both sides' clauses: `ids_placed`, `acts_rec`, `ranges_apart` and `all_came` |
| The lives the server keeps (`led_ok`, shell/story.rs) | `lives_at` in ptojoin's form: places of IDs, not of tokens, and `recs_told`. So the recovery histories too go on from turn to turn |
| A new connection (`lemma_accepted_life`) | `accepted_ok` of the draw with the static reset key in it (`rand_keyed`), and its parameters are `tp_for` the configuration and the token |
