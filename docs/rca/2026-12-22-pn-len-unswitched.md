# seal_ct_into's shipped code branched on the secret packet number length

- **Defect**: `quic::pkt_ct::seal_ct_into` builds the packet number field, frames and padding by selecting each byte among
  four candidates under masks of `pn_len`, which is declared secret (RFC 9001 §9.5). `pn::pick4` made the four masks from
  `pn_len` again for each byte. LLVM recognised each mask as `sext(pn_len == k)`, saw that it does not change in the loop
  over the packet's bytes, and unswitched the loop on it: after four peeled iterations the shipped x86-64 code had
  `cmp $0x1,%dl; jne`, then `cmp $0x2,%dl` and the others, each with its own copy of the loop. So a branch and the code
  that ran depended on the packet number's length.
  - The reach is small: the server sends 4-byte packet numbers only, so `pn_len` was 4 in every packet it sealed. The
    function's contract allows 1 to 4 and declares it secret, and nothing in its callers' proofs ruled the others out.
  - `open_ct_into`, where the length comes from the peer's protected header, uses `pick4` outside a loop. No branch on the
    length was found in its code by reading, and the judge does not accept it yet.
  - Fix: the masks are made once, by `pn::masks4`, which is `#[inline(never)]`, and `pick4m` selects under them.
    `crypto::gcm_sel::masks`, the same construction, is out of line too. The loop is compiled once and holds no compare
    of `pn_len`.
  - The loops around it changed too, for the judge's sake and not for the leak. The four candidates for an octet are four
    neighbours in one run (packet number, frames, zeros), so each loop now slides a window over it and reads one octet an
    iteration instead of four, and stores through `byte_put`, out of line with its own bounds compare.
- **Escape**: ct-check's MIR-level check sees masks and no branch, and is right about the MIR. ct-binary reads crypto's
  object code, not quic's. The CT-ASM judge rejected the root, but the root was on `tools/ct-asm-pending.txt` as DOM-LEN
  (a bound the domain could not state): the judge stops at the first site it cannot accept, so the numeric site hid the
  branch behind it. It came to light when the numeric site was closed (the `SlotImm` fact) and the next stop was the
  `jne`.
- **Class**: C14, binary-level constant time below the MIR proof. The same defect as 5e pre C1 (`ct_mask`): a mask
  computed where LLVM sees that it is a bit's sign extension becomes a loop-unswitched branch.
- **Catch**: the CT-ASM judge, a verified checker, refuses a branch on a secret flag. For a root it accepts, this class
  cannot recur. For a pending root the reject says only that something is wrong at or after the site it names, so a
  pending line is not evidence that the rest of the root is constant time. This stays open until the pending file is
  empty; verify.sh fails while a line remains.
- **Evidence**: with the masks inline the judge stops at the `jne` (`gdom: ctasm: @a8866`, with `rdx` marked secret in
  the state before it). With `masks4` out of line that branch is gone from the object code.
