# A datagram to a second address of the server's moved the connection there (dq-local-addr, 2026-12-27)

- **Defect**: fixed; in the server. Bound to every address of a host with several, it took an open connection's datagram that came to another of them for one on a new path, and answered it from there: to the very address the peer used in the handshake,
  if that had not changed. RFC 9000 §9 and §18.2 forbid that to an endpoint whose peer sent disable_active_migration; §9.6 has no way at all to move a connection to a new server address in mid-connection.
- **Effect**: a client that keeps to the RFC never sends so. One that does, or someone on the path who sends its packets on to another address of the server's, had the server probe, and then send, from an address that the client discards (§9.6), and use a second connection ID on it.
- **Escape**: two exceptions said "we never send from another local address". That was a remark about the code, with no clause behind it. It was true while the history had no local address, which is also why the kernel could choose the wrong one (`mc-os-local`). The fix of that put the
  local address into `Addr`, so that it became half of what tells two paths apart, and the remark false. Nobody read the exceptions again: nothing ties one to the fact it rests on.
- **Class**: C20 RFC SCOPE: an obligation filed as not ours, on a reason that no proof keeps true.
- **Catch**: the two sentences are cited now at a clause of the master statement, `master::stays_home`, proved of every life the server has (`stays::lemma_lift_home`, in `accounts_proved`), and asked by `sent_allowed`: every datagram of a connection leaves from the address it began
  at. The shell has no path for one that came to another (`theorem::elsewhere`), so it drops it with no Stateless Reset, one of the two things §9 lets it do. The third exception that gave this reason (§9.5) now names the clause. An exception whose reason is what the server does, and not what it is, names the
  clause that proves it.
- **Both sides**: `critic::homes::lemma_new_address_rejects` refuses the old behaviour, `slot_paths::lemma_moved_server_rejects` the step that made it; `critic::ends::lemma_move_ignored_rejects` still refuses a server that ignores a client whose own address changed, at the connection's address.
- **The rest of the class**: the 67 exceptions with "never" in their reason were read. The others rest on a type that cannot say the thing (`SpecTp` without preferred_address, `Level` without 0-RTT, 8-byte connection IDs), a spec fn they name, or on this being an origin server.
- **Evidence**: `stays_at_the_address_the_connection_began_at` (crates/shell/tests/respond_g.rs), which fails at 0817908e5, before the fix: "sent from a new address".
