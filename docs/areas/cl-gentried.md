# cl-gentried: the generation left behind (`packets_opened`)

`packets_left::left_behind` is gone from `corner_at`. What it left out is now asked and proved.

## Rulings (RFC 9001 §6.1 to §6.5)

- The keys before the last used have to be tried while no packet of the last one came (`heard_out::must_try`; §6.5: old keys are
  retained until a packet with the new keys is opened). So a server that updates its own keys and then drops the old ones is not
  allowed by the statement (`critic::drops::lemma_old_keys_deaf_rejects`).
- A generation that the server begins between the turn's clock read and the datagram (a timer's probe under new keys) takes nothing
  from the client's packet: what had to be tried at the read still has to be (`must_try`'s last disjunct).
- Open: how long the old keys are tried once a packet of the new ones came (row e4-gen-tried). The statement asks nothing then
  (`lemma_old_keys_after_new_rejects`).

## How it is proved

- quic `kp_history`: the phases move on only from one a packet of which was opened (`phase_opened`), but from the first.
- `heard_out::old_held`: a generation that no datagram showed has no number in the key phase's record.
- `gen_held.rs`: between a turn's clock read and its datagram, a run induction. No unit there takes a datagram up (`calm.rs`), so no
  packet comes under keys past the next after the last used at the read, and a newer generation in use since is the server's own,
  begun with a packet sent under it (`held_kp`). The walk is by units and not a state invariant: a `Pump` can replay a kept datagram.

## Near the cap

`packets_left::lemma_one_met` takes up to 7.4M of 8M (seed 4), above the 7M the handover rule keeps to; split it at the next merge that
adds to it.
