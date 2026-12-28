# cl-gone: `gone_ok` of every `Act::Gone` (row e5-deadlines, premise `acts_left`)

Branch `phase-cl-gone`, on `phase-cl-acts2`.

## Proved

| Step | What | Where |
|---|---|---|
| 1 | of a connection to one address that was over once it took a packet (the client's CONNECTION_CLOSE, or a violation seen in that packet): the packet came first of its datagram, nothing had ended the connection before it, it asked for no retirement, and there is no other ground (reset token, numbers used up, path asked). It is kept three PTOs from that packet on (RFC 9000 §10.2), the period `end_at` names | `gone_closed::lemma_gone_packet`, from `gone_took` |
| 2 | of a connection to one address that we closed: a close of ours went out, the client had proved its address, and nothing had ended the connection before the last datagram it sent while open | `gone_closed::lemma_gone_ours`, from `gone_kept` and `gone_took` |
| 3 | a client that never proved its address is excused only if the acts show a reason a close of ours would carry and nothing live after it (`shut_said`); an abandoned handshake is proved through the timer | `over_why::lemma_held_said`, `gone_told::lemma_gone_how_said`, `gone_idle` |

`gone_idle::gone_excused` is what `act_ok::gone_left` still assumes: several addresses, or a ground of `gone_else_said` (`end_told`, or `unproved` and `shut_said`) or `failed_shut`, and not
`gone_closed::closed_by_packet` or `closed_by_server`. No statement changed and the server did not change.

## Left

- A close of ours to a client that had not proved its address, or after something else had ended the connection.
- A close that really was held back from a client that had not proved its address: `shut_unsaid`'s three-PTO wait and `!close_fits`.
- An end by a packet that came behind another of its datagram (needs `woven::whole_one` of cl-quits), or in the first datagram of all, or for what TLS made of it.
- `told_retire`, a reset token, numbers used up, a path that failed.
- **Several addresses** (row mm-rec-paths). Needed of `cl-recpaths`: its `paths_rtt::lemma_paths_told` (step 4 of docs/areas/cl-recpaths.md), that is
  `paths_told(a, s, m)` at every view of an open slot, so that `rtt(h, cfg, l, a, x)` has the `smoothed` and `var` of the recovery path of each
  address `x`; and, of row mm-path-act, that `current_path(h, cfg, l, a)` is the address of quic's active path. From these `home_pto::lemma_pto_is`
  gives the probe timeout that `gone_idle`, `gone_waited` and `gone_closed` read through `three_ptos`.
