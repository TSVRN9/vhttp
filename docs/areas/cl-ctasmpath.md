# Area: path-sensitivity and the analyser of crates/ctasm

Goal, with `phase-ctasmmerge` (docs/areas/cl-ctasmmerge.md: the roots, the stage merge, the lanes): every root that touches a
secret is constant time in the shipped binary, by the proved judge. This session has the inference (`infer_*.rs`), the facts it
keeps per call path, and the judge rules those facts need. The design is docs/design/ct-asm.md §17.

## What others do

BoringSSL (under quiche) marks secrets undefined and runs its tests under Valgrind; Ledger's cargo-checkct runs a symbolic
check of compiled code in CI. The first covers only the paths a test takes, the second trusts its engine and its bounds. A
study of eight libraries over several compilers (arXiv 2410.13489) finds source patterns taken for safe turned into
secret-dependent code in the binary. So: the linked executable, every path, a certificate, and a small proved checker. The search
may be as clever as it likes; a wrong one is a reject.

## Steps

| | Step | State |
|-|------|-------|
| 1 | Zone facts of view lengths, one name for a class of equal variables (§17): the three hkdf roots | accepted at 10681e80; phase-ctasmmerge has since deleted them, no shipped caller being left |
| 2 | `check_nodes`: numeric loops, points kept apart, the judge rules of §17.2 | accepted by phase-ctasmmerge (its report: a27b7e4e8 with 37687988's inference and its visiting order, 1393 s); refused on dd83c667 with this branch's order; see Open |
| 3 | `rsa_arith_ok`: the end of memset's `rep stos` from the facts' bounds | accepted on an unpushed merge with phase-ctasmmerge dd83c667 |
| 4 | A witness and a control for each judge rule | done; the judge before them refuses each witness |
| 5 | Verus on 5 seeds | ctasm and loader pass, each fn under 8,000,000; crypto not run |
| 5b | The merge with phase-ctasmmerge and the stage, then `ct-check.sh`, `ct-binary.sh`, gate demos, pins and the pending file in full | open; phase-ctasmmerge has the merge |
| 6 | Time: `check_nodes` takes about 2000 s of CPU | open; see below |
| 7 | One machine model with `crates/x86` | open, after the pending list is empty |

## Choices

- Facts are stated, not ranked: three attempts that ranked 64 facts moved the stop and did not remove it.
- The judge changes only where no fact over its terms could say what an instruction does; each such rule is proved and has a witness.
- A join searches for a fact for at most 10,000 steps: 99.9 % of those found took under 5,500, those not found 88,000 on average.

## Where the time goes

`check_nodes` has 12,000 entries and ten visits an entry, because loops are nested over calls and each call path has its own
entries. An entry carries about 200 facts and 110 stack slots, most of them of the outer frames, which the instruction does not
touch. The next step is to carry those beside the system and not through it. No single function is above a quarter of the time, and
the machine's own timing varies by half, so smaller changes cannot be told from noise without running both builds side by side.

## Open

- `check_nodes` depends on the order entries are visited in. On dd83c667's build, `infer_g.rs` as here refuses it at 67f39 and
  b9f65: the outer slice bound `s-1832 + s-1816 <= L0` is stated on both paths into b93b2 (`rsasp1`, after `byte_at`) and is gone
  after the join. phase-ctasmmerge's order (deepest frame first, then lowest address) avoids it; it should be kept at the merge.
- Tried and taken back: in `join_facts`, facts both sides state outside the cap of 64 (commit "infer: a fact both sides of a join
  state is outside the join's cap"). The other roots were accepted and ctasm verified on 5 seeds, but `check_nodes` had no verdict
  after 5000 s, against about 2000 s before. Carrying the outer frames' facts beside the system (step 6) is the way to have both.
- Not run on this branch: `ct-check.sh`, `ct-binary.sh`, the gate demos, `verify.sh`, crypto's 5 seeds. The pins and
  tools/ct-asm-pending.txt are unchanged: no line leaves before a full run on the merged branch.
