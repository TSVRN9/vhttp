# Area: memory, second part (cl-membound2)

Follows docs/areas/cl-membound.md, which says what one connection's cap is made of. Rows are ids of docs/carryovers.tsv.

| # | What | Rows | State |
|---|---|---|---|
| 0 | Every buffer in a memory sum is made once at its proved size; no growth factor | mem-exact-flag | done |
| 0b | The same for quic's small lists, charged at their length while they grow by pushes | mem-pushed-len | done |
| 0c | The buffers made by `Vec::with_capacity`, whose capacity std bounds from below only | mem-with-cap | open |
| 1 | What a turn, and start-up, hold at their peak: the statement, the list of allocation sites, then a byte bound per function, composed upwards | | not started |
| 2 | No address, and nothing not yet validated, holds more than its share | bind-maxconns | not started |
| 3 | Tables that grow on a gated packet only; a smaller number a connection without narrowing a contract | cat-C10 | not started |

## Choices

- 0: the configuration keeps what a flight reads. Holding the chains' DER beside the Certificate messages kept each
  certificate twice, and an RSA key's e, p and q were read by nothing after the load. Dropping them takes 916,472 bytes off
  the cap and zeroes two secrets at boot.
- 0: `Octets` and not `CapVec` for the configuration. The secret-reach check follows the key into its holder, and a
  `CapVec`'s count would need a new `length` entry in tools/ct-driver/taint.txt, whose numbers may only fall.
- 0: chains in arrays of `MAX_CHAINS`, so the lists have no buffer to bound.
