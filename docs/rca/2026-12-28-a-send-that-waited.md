# A send that waited stopped the whole server (C10)

- **Defect**: `crates/os` made the server's socket without `SOCK_NONBLOCK` and called `sendmsg` with no flags. The kernel charges a datagram to
  the socket's send buffer until it has left the host, and one to an on-link address that does not answer ARP waits about 3 s on that address's
  queue, which alone may hold as much as the default send buffer (212,992 octets). The next `sendmsg` slept in `sock_alloc_send_pskb`. The server
  has one thread: it read no datagram, fired no timer and saw no SIGTERM. A long header of an unknown version from a spoofed source earns a Version
  Negotiation packet, so no handshake is needed.
- **Reproduced**: two network namespaces joined by a veth pair, 10.9.0.0/16; the attacker sends such datagrams from 8 addresses of the net that
  answer nothing, beside an honest client that probes every 100 ms. Before: 1 of 79 probes answered, the server's `wchan` `sock_alloc_send_pskb`.
  Without the attack: 80 of 80.
- **Escape**: `Io::recv` is stated as "the one method that waits", and nothing held the other calls to it. Every clause on waits (E2, `sleep_ok`,
  `no_wait_over`) reads `Call::Wait` alone, and a `Send` in the log looks the same whether it took a microsecond or a minute. Audit row aud-s3
  noted "the blocking socket" and was closed for the ignored result only.
- **Class**: C10, resources an unauthenticated peer can exhaust.
- **Catch and fix**: verified code now names the socket's type and flags (`sys::SOCK_KIND`: `SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC`), and
  `socket_calls`, a part of `started` and so of `served`, asks for that value; a turn's calls (`turn_call`) have none that changes it. So no
  `recvmsg` or `sendmsg` of a run can wait, and a send with no room is a lost datagram, which `Io::send` already allows. Critic:
  `lemma_socket_calls_blocking_rejects`. `crates/os` checks the value against libc at compile time.
- **Rest**: of the other calls in a turn, `write` to standard error can still wait (row mc-os-log). The server no longer stands still under the
  attack above, but its datagrams are still dropped while the send buffer is full: row os-sndbuf-full.
- **Evidence**: `the_socket_does_not_block` (crates/os/tests/process.rs) failed before the fix, `flags 02000002`; after it, the run above ends
  with the server in `ppoll`.
