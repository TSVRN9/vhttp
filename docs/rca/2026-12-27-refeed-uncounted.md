# A datagram read twice counted its bytes on no path

**Defect.** `receive` reads a datagram, gives TLS what it brought, and, if that completes the handshake, reads the datagram again for its
1-RTT packet (`refeed`). The second reading counted 0 bytes, because the first had counted the datagram. But the first counts only on a
path held. If the datagram came from an address new to the connection, and the CRYPTO bytes that complete the handshake were there
already, the second reading adds the path, and its history began with `Recv(0)`: RFC 9000 §8.1 says to count all of the payload bytes. So the
server could send less there than it may, and could send a PATH_CHALLENGE in less than 1200 bytes when the limit had room for more
(§8.2.1). It never sent more than it may.

**Root cause.** "The datagram was already counted" was taken as so, not proved: it is so only of a path the connection held. `conn_fed`
said how many bytes at most a call counts (what the limit needs) and nothing of how many at least.

**Fix.** The second reading counts `pipe_step::again_len` bytes: none on a path held, all of them on one that is not. 

**What closes the class.** `conn_counted::counted_fed`, part of `conn_fed`: if the connection is open after a call and has the datagram's path,
at least the datagram's bytes are counted there. It is ensured of `receive`, both readings together, so a reading that counts less does
not verify (`lemma_uncounted_rejects`). `paths_heard` says also that a retired path counts none.
