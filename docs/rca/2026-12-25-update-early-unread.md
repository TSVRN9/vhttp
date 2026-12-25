# The close for an early key update was refused where the packet's payload did not parse (MM-152, cl-causes, 2026-12-25)

- **Defect**: `may_close` gave KEY_UPDATE_ERROR (RFC 9001 §6.2, §6.4) only for a packet that could have been taken: its payload parses, its generation is one past the newest *opened*, and for §6.4 it is the late one that has the older keys.
  Three lawful closes had no ground. (1) A packet of a second update whose frames do not parse: the generation is judged before the frames are read. (2) The packet that began the first update opened, and was dropped afterwards (no place for it), so no
  `Opened` has its generation. (3) The packet that comes last has the newer keys and the lower number, the older-key one came before it.
- **Escape**: the clause was written as a variant of `taken_ok`, and was open in `closes_known` (row mm-close-early), so nobody had tried it against the server. cl-r9 proved what the server's closes have (`key_early.rs`) and found the three.
- **Class**: a permission stated through what the server does with a packet, where the RFC speaks of what the client did with its keys.
- **Fix**: `may_close` has `update_early` and `keys_crossed`: which packets came under which keys (`came_under`, read or not), and what we had acknowledged. `closes_known` has no arm of its own for the code any more.
- **Catch**: both are proved of every KEY_UPDATE_ERROR close of the server's lives (`accounts_proved`), with loss recovery's acts too (`blind_early.rs`).
- **Evidence**: `critic/drops.rs`: `lemma_early_close_rejects`, `lemma_old_keys_close_rejects` (accepted now), `lemma_awaited_rejects`, `lemma_updates_awaited_rejects` (without such packets there is no ground).
