# The server ran on without the DF bit

Defect: RFC 9000 §14: "UDP datagrams MUST NOT be fragmented at the IP layer." At startup the server asks the kernel to set the DF bit
on what it sends. When the kernel refused, the shell recorded `Ev::DfRequested { ok: false }` and served all the same, so every
datagram of that run could be fragmented.

Escape: `Server::boot` ensured only that the answer was recorded. A record of a failed request is true, and no statement read its value.

Class: C7 (a required action missing), behind an event that records an outcome which nothing asks about.

Catch: a postcondition. `Server::boot` (crates/shell/src/server.rs) ensures `r is Ok ==> df && ..`, `Err(None) ==> !df`, and that the
history of a server that boots starts with `Ev::DfRequested { ok: true }`; every turn keeps that prefix. That the kernel then sets the bit
on each datagram stays a premise (TRUSTED.md (iii).4).

Evidence: those ensures; no test makes the kernel refuse the option.
