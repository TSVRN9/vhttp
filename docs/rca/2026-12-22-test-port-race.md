# A test's server lost its port to another test's client (2026-12-22, cl-membound2)

- **Defect**: `an_ignored_signal_stays_ignored` (crates/os/tests/process.rs) failed once in a full quick.sh with `server:
  cannot bind the address: errno 98` and "no answer". The test bound port 0 to learn a free port, closed that socket and
  started the server on the port. Until the server binds it the kernel may give it to any socket bound to port 0, and
  the other tests of the file, which run at the same time, bind their clients so. crates/os/tests/interop.rs picked its
  port the same way. The server was right to refuse.
- **Escape**: the race is rare: 60 runs one after another and 150 runs six at a time did not show it again.
- **Class**: C18 (the tests around the binary; a check that depends on timing).
- **Catch**: `common::port_for` takes ports below the kernel's range for port 0 (`ip_local_port_range`), so no client can
  be given one, and never the same one twice in a process; both files use it. A test and not a proof: the port is chosen
  by the test, outside the server. What is left: a socket that names such a port itself, on purpose.
- **Evidence**: the failing output above. The race itself was not reproduced on demand.
