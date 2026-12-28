# cl-gone: `gone_ok` of every `Act::Gone` (row e5-deadlines, premise `acts_left`)

Branch `phase-cl-gone`, on `phase-cl-acts2`.

## Proved

| Step | What | Where |
|---|---|---|
| 1 | of a connection to one address that its client closed: the CONNECTION_CLOSE was in the first packet of its datagram, nothing had ended the connection before it, the packet asked for no retirement, and there is no other ground (reset token, numbers used up, path asked). It is kept three PTOs from that packet on (RFC 9000 §10.2), the period `end_at` names | `gone_closed::lemma_gone_closed`, from `gone_took` |

| 2 | of a connection to one address that we closed: a close of ours went out, the client had proved its address, and nothing had ended the connection before the last thing it did while open (a datagram, or a packet that itself ended it) | `gone_closed::lemma_gone_ours`, from `gone_kept` and `gone_took` |

`gone_idle::gone_excused` is what `act_ok::gone_left` still assumes: several addresses, or a ground of `gone_else` or `failed_shut` and not
`gone_closed::closed_plainly` or `closed_by_server`. No statement changed and the server did not change.

## Left

- A close of ours to a client that had not proved its address, or after something else had ended the connection.
- **A client that never proved its address** (`unproved`, every abandoned handshake) is excused although no close may have been held back. `lemma_gone_how` must
  say of its held branch which reason the close had.
- A client's close that is not plain: behind another packet of its datagram, or the first datagram of all.
- `told_retire`, a reset token, numbers used up, a path that failed.
- **Several addresses** (row mm-rec-paths). Needed of `cl-recpaths`: its `paths_rtt::lemma_paths_told` (step 4 of docs/areas/cl-recpaths.md), that is
  `paths_told(a, s, m)` at every view of an open slot, so that `rtt(h, cfg, l, a, x)` has the `smoothed` and `var` of the recovery path of each
  address `x`; and, of row mm-path-act, that `current_path(h, cfg, l, a)` is the address of quic's active path. From these `home_pto::lemma_pto_is`
  gives the probe timeout that `gone_idle`, `gone_waited` and `gone_closed` read through `three_ptos`.
