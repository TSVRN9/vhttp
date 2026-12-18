# gate-demos exits 1 with no message after the SHA-BLK merge

## Defect
The declassify-binary demo in `scripts/gate-demos.sh` finds a call to delete in p256_ecdsa_sign with a grep for the
demangled relocation `R_X86_64_PLT32 crypto::ct::declassify::<u64>-0x4`. After SHA-BLK, both u64 calls in
p256_ecdsa_sign relocate against the instance's section symbol (`.text._RINv..._6crypto2ct10declassifyyEB4_`), the
form SHA-BLK taught `declassify-binary.sh` to accept (RCA 2026-12-15-declassify-section-symbol). The grep found
nothing. Under `set -e -o pipefail`, `l=$(grep .. | cut ..)` then stopped the script before its `die` line, so
mergegates reported `gate-demos: 1` with no line naming the cause.

## How it escaped
SHA-BLK changed the gate's accepted forms but not the demo that cuts a call out of the real build. The demo's
codegen-unit layout on the agent's branch still gave the demangled form; the merge changed it.

## Class and catch
1. A demo that reads the real build must accept every form the gate accepts: the grep now takes both forms.
2. Any gate script that stops on `set -e` must say where. gate-demos.sh now has an ERR trap that names the line and
   exit status, so a failing command can no longer end the run silently. This is a diagnostic fix; the gate already
   failed closed.
