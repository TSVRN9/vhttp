# A free port taken before the server bound it (C19)

- **Defect**: `cargo test -p os` failed once in prepush.sh, on a tree whose shipped code had passed: `answers_ipv4_and_ipv6_peers`, "no answer from
  127.0.0.1:45017", after 100 tries.
- **Escape**: the tests found a port by binding port 0 and closing the socket, then named that port to the server. A socket of a test
  beside it could take the port in between; the server then rightly exited ("cannot bind the address: errno 98"), the helper did not look, and
  the client asked a dead server until it gave up. `interop.rs` had the same, and took "the port is held" for "the server holds it".
- **Class**: C19, load-sensitive: the verdict depended on what ran beside it.
- **Reproduced**: in a network namespace with 32 ephemeral ports the old tests fail 7 of 25 runs; the new ones 0 of 25, two
  collisions among them.
- **Catch and fix**: one helper for both files, `crates/os/tests/common/serve.rs`: it returns when the child process itself holds the port (its socket's inode in
  `/proc/net/udp`), and takes another port when the child exits. No test waits on a clock for the server to start.
- **Limits**: nothing stops a new test from writing the old pattern.
