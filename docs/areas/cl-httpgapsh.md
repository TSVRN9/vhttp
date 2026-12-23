# Area: the server as a program (cl-httpgapsh)

What an operator meets: `crates/shell`, `crates/loader`, `crates/os`. The aim is one sentence: everything between a
system call's return and the next system call is verified, from `main` to the exit code.

## Order

1. **HTTP gaps** (done): methods, preconditions, Date's exception, 421 by the certificate's names.
2. **The adapter is system calls only.** `shell::sys::Sys` is a trait of raw calls: no requires, no ensures, byte
   buffers and integers only. Over it, verified: the socket address's encoding, which options the socket gets (DF) and
   in what order, the wait computed from a deadline, reading the operator's files, the refusal's text, the exit code,
   and `main` itself. `crates/os` keeps one method per system call. Closes the shell's part of
   `sc-cf-shell-exceptions` and narrows `cat-C9` and `req-12`.
3. **Shutdown.** SIGTERM or SIGINT arrives as a readable descriptor (signalfd), so no handler runs beside verified
   code. Then: no new connection; one connection per turn gets h3's GOAWAY (RFC 9114 §5.2), so a turn's cost bound
   stays; requests already accepted are answered; a connection whose HTTP/3 has not started is closed at once (no request
   of its was taken); after five seconds (`shell::DRAIN`) every connection left is closed with H3_NO_ERROR; the process
   exits 0 then, or as soon as no slot is left. It does not wait out the closing states: its socket closes with it
   (RFC 9000 §10.2). A second signal does not shorten it: the
   deadline does. Stated in the server theorem as units, not beside it.
4. **Configuration.** Every accepted configuration is safe and every refusal is exact: `Server::boot`'s ensures says
   `None` exactly when `spec_load` refuses, and the operator reads which clause (`LoadErr`) and not only "refused".
5. **Review of the whole path** by a fresh reader, and what it finds.

## Owned elsewhere

- Wiping secrets (`tr-43`): branch phase-cl-zeroise2, up to compiler copies.
- `aud-F15`, `cat-C15-teardown`: branch phase-cl-membound.
- The handler API, logging, and the static build without libc. `Sys` is meant to be the interface that build fills.

## Decisions

- The listener stays one UDP socket and one thread. quinn and quiche's own server do the same per endpoint.
- signalfd over a handler with a flag: no asynchronous write into the process, and the wait wakes by itself.
- `ppoll` over `SO_RCVTIMEO`: one wait for both descriptors, and no socket state to set per turn.
