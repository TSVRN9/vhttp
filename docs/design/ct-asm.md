# CT-ASM: a verified constant-time checker for the shipped machine code

Status: design (CT-ASM phase 1, 2026-12-09). Nothing here is in force yet. Phase `ctasm` on the roadmap owns the
implementation; carryover `sc-ct-asm` tracks it. Interfaces: `crates/ctasm` (stubs). Plan:
`2026-12-09-ct-asm.md` (roadmap row `ctasm`).

## 1. Why

`ct-check` proves constant time over MIR (`ctmir::pipeline::pipeline`, `report_sound`). It cannot see codegen. On
phase-sc, LLVM lowered P-256's masked select `sel_pt`, once inlined into the ladder, into `bt %rax,%r12; setb %al;
jae`, where `%r12` holds a byte of the secret scalar. The result was one branch per scalar bit in `scalar_mult_ct`
(docs/rca/2026-12-09-scalar-bit-branch.md, on phase-sc-aeadcost). The binary regime of the time (`scripts/ct-binary.sh`)
gave no warning:
- its digests detect change, not leaks;
- its structural rules pinned other functions;
- the audit record's jump count was typed by hand and wrong.

The bug is still in the build measured below (§2.5). The owner judged that regime too brittle. CT-ASM replaces it
with a checker written and proved in Verus that reads the linked executable. Its theorem states constant time for the
machine code that ships.

## 2. Measurement (phase-sc 38e02b07)

Build: `scripts/ct-binary.sh` (the shipped invocation, `scripts/ct-lib.sh` `shipped`). It writes
`target/ct-binary/release/server`, the one ELF executable today (PIE, dynamically linked against libc.so.6 and
libgcc_s, not stripped, sha256 `2058ec56...edd6d`). Every measurement script was a throwaway Python read of `objdump`
and `readelf` output. None of it is in any guarantee path.

### 2.1 The 39 manifest roots in the linked executable

There are 14 crypto roots (`tools/ct-driver/manifest.txt`) and 25 glue roots (`manifest-parsers.txt`).

| Class | Roots | Evidence |
|---|---|---|
| Present, `GLOBAL DEFAULT FUNC` (14) | `aes128_encrypt_block`, `sha256`, `sha256_block`, `hmac_sha256`, `hkdf_extract`, `hkdf_expand`, `p256_public_key`, `p256_ecdh`, `p256_ecdsa_sign`, `tls::hkdf_label::hkdf_expand_label`, `quictls::keys::packet_keys`, `quic::pkt_ct::seal_ct`, `open_ct`, `quic::cid::reset_scan` | symtab of `server` |
| Present, `LOCAL` (1) | `tls::hs_exec::ct_eq32` (a private fn: internal linkage, ABI open to LLVM's rewrites) | symtab |
| Inlined into callers (10) | `rsa_pss_sign_inner` (pub(crate), into `rsa_pss_sha256_sign`, a non-root); `tls::schedule::{handshake_secrets, master_secret, app_secrets, finished_key, verify_data}` and `derive_secret` (into the TLS state machine, non-root code); `quictls::keys::initial_keys`, `quic::pn::pn_len_sel`, `quic::route::ct_eq_token`, `siphash24_16` | defined `T` in their crate's `.rcgu.o` (or not at all) with no external reference; absent from `server` |
| Dead in `server` (4) | `aes128_gcm_seal`, `aes128_gcm_open` (quic calls `gcm_sel`), `token_key` (its quic caller is dead) | `U` in quic's unit, absent from `server` |
| Not linked (10) | every `shell::load::*` root (shell ships at the cutover, tr-66) | no shell code in `server` |

So 10 roots hold secret code merged into non-root functions. Neither ct-check's MIR theorem nor any binary check
covers that code as compiled. CT-ASM requires every root to be out of line (CTASM-R11).

### 2.2 The closure

The closure is computed by recursive descent from the 15 present roots: direct `call`/`jmp`, and `call *disp(%rip)`
through GOT slots, resolved by `.rela.dyn`. Calls into the panic and allocator paths are cut. The result is 46
functions and 10,093 instructions with padding (`int3`) dropped.
- 110 calls go through GOT slots. All but the libc imports carry `R_X86_64_RELATIVE` relocations to functions in
  the image. Some are hoisted into registers: `seal_ct` does `mov GOT(%rip),%r12 ... call *%r12`. The domain
  therefore needs code-pointer constants (CTASM-R8).
- libc imports reached on completing paths:
  - `memcpy`, from 9 roots (`sha256::compress` copies 256 bytes of message schedule with
    `mov $0x100,%edx; call *memcpy@GOT`);
  - the allocator (`__rust_alloc[_zeroed]`, `__rust_dealloc`, `RawVec::grow_one`), from 5 roots (`hkdf_expand`,
    `hkdf_expand_label`, `packet_keys`, `seal_ct`, `open_ct`).

  See CTASM-R9, R17 and R18.
- None: `div`/`idiv`, VEX/EVEX encodings, jump tables, stack realignment, `alloca`.
- Present: SSE2 only, about 900 instructions, from LLVM's vectorisation of byte loops and the `pmovmskb` compares in
  `ct_eq32`, `tag_ne` and `reset_scan`.

### 2.3 Opcode census (the decoder subset)

The closure holds 242 (prefix, opcode, REX.W, ModRM class) groups. Prefixes: `66` (SSE and 16-bit), `f2`/`f3` (SSE
moves and `pshuflw`/`pshufhw`), `2e`/`66` runs (only in multi-byte `nopw`). Opcodes, one-byte map:

`00 01 03 04 08 09 0a 0b 11 13 19 20-25 29 2b 30-35 39 3b 3d 50-5f 72-77 79 80 81 83 84 85 88 89 8b 8d 90 a8 b0
b5-bf c0 c1 c3 c6 c7 d0 d1 d3 e8 e9 eb f6 f7 ff`

Two-byte map (`0f xx`):

`0b 10 11 1f 28 29 42-45 47 49 57 60-62 64 67 68 6a 6c 6e 6f 70-74 7e 7f 82-89 92-95 99 a3 a4 a5 ac af b6 b7 c4
c8-ca ce d6 d7 db df eb ef fc`

ModRM classes: register, `[base+disp]`, SIB with index (`(%rsp,%rcx,4)` 126 times), RIP-relative. The decoder
groups of the plan follow this split:

| Group | Opcodes |
|---|---|
| ALU | `00`-`3d`, `80`/`81`/`83`, `84`/`85`/`a8` |
| moves | `88`-`8d`, `b0`-`bf`, `c6`/`c7`, `0fb6`/`0fb7` |
| control | `50`-`5f`, `e8`/`e9`/`eb`, `7x`, `0f8x`, `ff /2 /4`, `c3`, `0f0b`, `90`, `0f1f` |
| shifts | `c0`/`c1`/`d0`/`d1`/`d3`, `0fa4`/`0fa5`/`0fac` |
| `f6`/`f7`, `0faf` | `test`/`not`/`neg`/`mul`/`imul`; never `div` |
| flags users | `0f4x` cmov, `0f9x` setcc, `0fa3` bt, `0fc8+` bswap |
| SSE2 | the `0f1x`-`0ffc` rows |

The in-binary `memcpy` of CTASM-R18 adds `f3 a4`/`f3 48 a5`/`f3 aa`/`f3 48 ab` (`rep movs`/`rep stos`). Anything
outside the subset is rejected (CTASM-R2). A new opcode in a later build fails closed and is added by a decoder
task.

### 2.4 Root signatures

Every present root takes only:
- `&[u8]` (a pointer and length pair);
- `&[u8; N]` or `&mut [u32; 8]` (one pointer to a fixed size);
- `&PacketKeys` (a fixed-size struct of arrays);
- integers (`usize`, `u64`, `u8`);
- `Ghost<_>` (zero-sized).

They return arrays, tuples or `Vec`s through an sret pointer, or scalars in `rax`. Labels are per parameter
(`#[ct::secret(..)]`). The `checked` lines of `expected-labels*.txt` show the inferred ones.

### 2.5 The live fixture

`scalar_mult_ct` at `0x875b0` (499 bytes) holds `49 0f a3 c4` (`bt %rax,%r12`) at `0x87738`, `setb %al`, then
`0f 83 0b ff ff ff` (`jae 0x87650`). Its bytes are saved in `tools/ct-fixtures/asm/scalar_mult_ct-38e02b07.hex` as
the must-fail gate demo. AEAD-COST's fix (phase-sc-aeadcost) makes the accept side.

## 3. Prior art

| Tool | What it checks, and how | What CT-ASM takes |
|---|---|---|
| ct-verif (Almeida, Barbosa, Barthe, Dupressoir, Emmi; USENIX Sec 2016) | LLVM IR. It reduces constant time to safety of a product program, then proves that with Boogie. The leakage model: branch conditions, memory addresses, operands of variable-time ops. Pointer values are public inputs. libc calls are stubbed by hand. | The leakage model and the treatment of pointers as public inputs (H5). Not the stubs: CTASM-R9 rejects imports. |
| Binsec/Rel (Daniel, Bardin, Rezk; S&P 2020) | x86 binaries, relational symbolic execution with SMT. Flat memory, no alias assumptions. Bounded: loops are unrolled up to a depth, so it is bug finding, not proof. | Binaries as the object of the claim, flat memory, relational statement. Not the bounded exploration: CT-ASM proves every path. |
| CT-Wasm (Watt, Renner, Gleissenthall, Stefan, Disselkoen, Stefan; POPL 2019) | A type system on Wasm with secret types: no secret branch, no secret address, no secret-dependent variable-time op. Mechanised soundness (Isabelle). | The shape of the theorem: a local judgement checked per instruction, soundness proved once as noninterference of the leakage trace. |
| Jasmin CT (Barthe et al., CCS 2021 "Structured leakage and applications to cryptographic constant-time and cost") | A type system on Jasmin source, carried to assembly by the certified compiler. Safety is checked separately (Jasmin's safety checker), and CT soundness assumes it. | Splitting safety (here: view safety, checked by the same analysis, CTASM-R3) from the CT judgement. |
| CompCert-CT (Barthe, Blazy, Grégoire, Hutin, Laporte, Pichardie, Trieu; POPL 2020) | Proves that a CT-preserving compiler keeps source CT. | The rejected route: proving rustc/LLVM preserve CT is out of reach, which is why CT-ASM checks the output instead. |
| RockSalt (Morrisett, Tan, Tassarotti, Tristan, Gan; PLDI 2012) | A verified x86 decoder from a grammar specification, for the NaCl checker. | Decoder specification as an encoding grammar per SDM table row, with a proved decoder and proved unambiguity (CTASM-R2). |
| Value-set analysis (Balakrishnan, Reps; CC 2004) and pentagons (Logozzo, Fähndrich; SAC 2008) | Binary analysis over memory regions with per-region offset ranges; intervals plus strict upper bounds `x < y` for array-bound facts. | The value domain (CTASM-R6). |
| valgrind/ct-grind (Langley 2010), dudect (Reparaz, Balasch, Verbauwhede; DATE 2017) | Dynamic: secret memory marked undefined and branches on it reported (ct-grind); timing distributions compared under Welch's t-test (dudect). Neither is a proof. | Sanity baselines only. The repo's dudect tests (`crates/crypto/tests/dudect.rs`) stay as such. |

## 4. Architecture

```
server (ELF bytes) ─┐
mir-<crate>.json ───┼─> ctasm::pipeline::asm_pipeline ─> report (asm-root <path> ok stack=<n> | absent | reject ..)
manifests ──────────┘         (verified; ensures asm_report_sound)
```

- Input channel: the existing `ct-front` binary gains one mode, `asm=<elf>`, which reads the files and calls
  `ctasm::pipeline::asm_pipeline` once (CTASM-R15). No new I/O shell is added. The dump and manifests are the ones
  ct-check already reads.
- `ctasm` depends on `ctmir`. It reuses `ctmir::json::parse`, `ctmir::schema::decode` and
  `ctmir::policy::parse_manifests`, so a root's labels in the ctasm theorem are `ctmir::pipeline::declared(m, pol,
  i)`: the same spec fn ct-check's `root_ok` uses. The label correspondence is proved, not compared by a script
  (CTASM-R12).
- Stages, each a module of `crates/ctasm`:
  1. `elf`: ELF64 image, symbols and dynamic relocations;
  2. `decode`: one instruction at an address;
  3. `seed`: a root's entry facts from labels and ABI;
  4. `infer`: the abstract states, by a fixpoint with fuel;
  5. `judge`: the verified certificate check;
  6. `pipeline`: the report and its ensures.

## 5. Machine model (spec; the claim's statement)

These modules are trusted specs under premise (v), "specs as the claim's statement". Each is a transcription of the
Intel SDM (decoding and semantics) or of the ELF gABI and x86-64 psABI (image and calling convention). They are
small and cite their tables.

### 5.1 Image (`ctasm::elf`)

`elf_image(bytes, img)` relates the file to an `Image`:
- loadable segments (vaddr, file bytes, zero fill, R/W/X);
- `STT_FUNC` symbols with value, size, binding and visibility;
- dynamic relocations: `RELATIVE`, `GLOB_DAT`, `JUMP_SLOT`, `IRELATIVE`;
- the `PT_GNU_RELRO` range.

The loaded memory at base `b` is the segments with `RELATIVE` relocations applied (`b + addend`). This is what P-OS
2 ("the loader maps the binary as built") gives. Import slots (`GLOB_DAT`, `JUMP_SLOT`) hold unknown external
addresses.

### 5.2 Decoding (`ctasm::decode`)

The spec is a relation `encodes(i: Instr, bs: Seq<u8>)` written forward, one SDM table row per clause, for the
subset of §2.3 (CTASM-R2). The exec decoder ensures `encodes(i, code[pc..pc+len])`. A proved lemma `lemma_unambiguous`
states that two encodings that are prefixes of the same bytes are the same instruction and length. So whatever the
CPU decodes at `pc`, if it is in the subset, is `i`. Reviewing the spec means reading each clause against its SDM row.

Byte registers (SDM Vol. 2 §2.2.1.2, Table 3-1): with a REX prefix, byte register numbers 4-7 are `spl`/`bpl`/`sil`/
`dil` (`Opnd::Reg`); without one they are the legacy high bytes `ah`/`ch`/`dh`/`bh`, bits 8-15 of rax/rcx/rdx/rbx
(`Opnd::RegH`, COORD-CT11). The rows LLVM emits them in, `mov r/m8, r8`/`mov r8, r/m8` (88/8A) and `movzx`/`movsx
r, r/m8` (0F B6/BE), decode them (`decode_ops::mrm_h`); every other byte row still refuses them (`byte_reg_ok`), so a
new use fails closed. `sem` reads and writes bits 8-15 (`merge_gprh`), and the judge moves taint lane 1 (`hi_byte`,
`merge_h`).

### 5.3 State and step (`ctasm::sem`)

The state:
- `rip`;
- 16 GPRs (`u64`);
- 16 XMM registers (`u128`);
- the six status flags, each `Option<bool>`, where `None` means architecturally undefined;
- memory as `Map<u64, u8>` with a writable set.

`step(img, s)` returns `Next(s', leak)`, `Halt(leak)` or `Fault`. `Fault` covers an access outside the mapped or
writable set, an undecodable `pc`, and an instruction outside the modelled set. The semantics are the SDM's for each
modelled instruction, with these choices:
- An undefined flag result is `None`. A branch, `cmov`, `setcc`, `adc` or `sbb` that reads a `None` flag is
  `Fault`. The checker never reads a flag it cannot prove defined (CTASM-R22).
- A `call` to a terminal entry point (CTASM-R10) is `Halt`.
- A `call` to an import slot is `Fault`: the model does not run code outside the image (CTASM-R9).
- `rep movs`/`rep stos` are one step over `rcx` elements.

A root run, `run_root(img, s0, n)`, takes at most `n` steps from `s0`. It stops as `Returned` when `rip` equals the
entry's return address and `rsp` equals the entry's `rsp + 8`. It may also end as `Halted` or `Faulted`. Before
either of those, it emits the trace of its leaks.

### 5.4 Leakage (`ctasm::leak`, `ctasm::doit`)

Each step emits:
- `Pc(rip)`, so every branch, call target and return target leaks;
- `Rd(addr, width)` and `Wr(addr, width)` for every memory access, as raw addresses, including stack pushes and
  pops, and `rep` ranges as `(start, count, width)`;
- `Vt(op, operands)` for an instruction not on Intel's DOIT list (Data Operand Independent Timing) and its
  data operands. In the measured subset that covers no instruction once `div` is absent. A secret operand to one
  fails, by construction of the judgement.
- `Declass(v)` at a declassify shim's call (CTASM-R13).

DOIT is Intel's published list of instructions whose latency does not depend on data operands. On Ice Lake and
later cores (the Core Ultra 7 258V included), the list holds only while DOITM (`IA32_UARCH_MISC_CTL[0]`) is set, and
Linux does not set it by default. That caveat stays in P-CPU. CT-ASM claims nothing about it.

## 6. The judgement (`ctasm::taint`, `ctasm::judge`)

### 6.1 Abstract state

The abstract state at each `pc` holds:
- per GPR, an `AbsVal`: 8 byte lanes, each `Pub` or `Sec`, plus a `Kind` and a `Range`;
- per flag, `Pub`, `Sec` or `Undef`;
- per XMM register, 16 byte lanes, `Pub` or `Sec`;
- per memory region, a list of `(offset range, Pub | Sec)` intervals.

Taint granularity is the byte lane (CTASM-R5). That way the public low byte of a `u8` argument stays public while
its upper bytes, the caller's garbage, are secret, and `movzbl`, `punpck*` and `pmovmskb` move lanes exactly.

`Kind` is one of:
- `Num`;
- `Ptr(Region)`, where a region is a root view `k`, the stack (offsets from the root's entry `rsp`), or the image
  (offsets from load base `b`);
- `Code(a)`, a code address, from `lea` of a function or a load from a RELRO GOT slot with a `RELATIVE` relocation;
- `RetAddr(d)`, the return address of call depth `d`.

`Range` is an interval `[lo, hi]` plus at most one strict upper bound `x < sym + c` against an entry symbol (a
public length argument): pentagons (CTASM-R6). The bound comes from a `cmp`/`jcc` pair such as the bounds checks that
guard every `panic_bounds_check` (117 of them in the closure).

### 6.2 What `ok_at(pc)` demands

At each reachable `pc`, with `i = decode(pc)` and `A = cert[pc]`:
1. **Control.**
   - A `jcc`, `cmov` or `setcc` reads only `Pub` flags. A `cmov` or `setcc` on a `Sec` flag is allowed: it is DOIT
     and leaks nothing, so its result lanes go `Sec`.
   - An indirect `call`/`jmp` target is `Pub` and of kind `Code(a)`.
   - A `ret` pops a `RetAddr(d)`.
2. **Memory.**
   - Every address is `Pub`, of kind `Ptr(r)`.
   - Its range plus width lies inside region `r`: a view's `[0, len)`, the stack's `[-depth, 8 + 8·stack_args)`, or
     a readable image segment.
   - A write goes to a writable view or the stack, never to the image. This is view safety, checked, not assumed
     (CTASM-R3).
3. **Variable time.** A non-DOIT instruction's data operands are `Pub`.
4. **Successors.** For each successor `pc'`, the transfer `post(i, A)` is below `cert[pc']`. Ordering: `Pub ≤ Sec`,
   ranges by inclusion, kinds equal or `Num` widened from nothing else, region intervals pointwise. The successors
   are both edges of a `jcc`, refined by its flags' known comparison; the return point of a `call` after the
   callee's summary (§8); none after `Halt`.
5. **Entry.** `seed_state(seed) ≤ cert[entry]`.

`cert_ok(img, root, seed, cert)` is `ok_at` at every `pc` reachable from the entry through `cert`'s own edges, plus
the entry condition.

### 6.3 Certificate, inference and fuel (CTASM-R7)

`infer` is exec Verus code. It computes `cert` by a worklist fixpoint:
- join at merge points;
- widen ranges at loop heads after 3 visits, to the nearest guard bound;
- per-call re-analysis (§8).

All of this is bounded by an explicit fuel. Running out is `Err(fuel)`, never an accept.

`infer`'s correctness is not proved. `judge::check_cert`, which is verified, re-validates `cert_ok` locally per
instruction. The soundness proof is about `check_cert` alone. That keeps the heuristics (widening points, join
order) free to change without touching a proof.

### 6.4 As built (Task B1, 2026-12-13)

The spec is `judge::cert_ok` over `judge_post::post` (`judge_mem`, `judge_ctl`, `judge_sse`), `taint_ops::le` and
`judge::seed_state`. Where it departs from 6.1-6.3:
- **Stack slots.** The state carries 8-byte stack slots with a full `AbsVal` (kind and range), so spilled pointers,
  callee-saved registers and return addresses keep their kinds. `call` pushes `Code(next)`; `ret` pops a public code
  address, or the root's `RetAddr(0)` at stack offset 0 (the root returns). Only depth-0 `RetAddr` exists.
- **Several entries per pc.** A callee reached from two call sites has one entry per return address; a successor
  must be below some entry at its pc. The certificate is context-sensitive like `infer`.
- **Flag origin.** The state records the `cmp r, r/imm` or `test r, r` that set the flags (`CmpFact`); a `jcc` on
  those flags refines the unsigned ranges and pentagon bounds of both edges. Any other instruction but `jcc`, `jmp`
  and `nop` clears it.
- **Declassify.** No shim-body check: the step emits `Declass(rdi)`, so either the traces part there (allowed) or
  `rdi` agrees, and the shim is entered with `rdi` public and analysed like any callee.
- **Ranges.** A number's range bounds its unsigned value, a pointer's its offset (modulo 2^64); the pentagon bound
  `x < len_k + c` reads a view's length, which the seed gives as `len < len_k + 1`.
- **Memory claims.** A region's public intervals claim agreement of their bytes inside the region; secret intervals
  claim nothing. `le` compares claims pointwise, so intervals need not be disjoint or merged.
- **Entry facts** (ruling 2026-12-13, Task B1b): `seed::entry_ok` states that every mapped address lies in the lower
  canonical half (< 2^47: P-CPU's canonical addressing and the narrowed OS role), that the load bias is a multiple of
  4096 (page-granular mapping, P-OS 2), and H2's stack by offsets from `rsp`. `lemma_view_no_wrap` (E1),
  `lemma_stack_no_wrap` (E2) and `lemma_base_align16` (E3) derive what the memory rule and the aligned SSE rule read.
- **`rsp` public at every entry** (Task B3a, 2026-12-13). `run_root` stops on `rsp`'s value (`rsp == rsp0 + 8` at
  `rip == ret`), so two runs whose `rsp` differed could stop at different steps: a cert with a secret `rsp` at a pc
  equal to `ret - b` would pass B1's rules and break lockstep. `post` refuses any state whose `rsp` has a secret lane.
- **Obligation of B3: declassify.** After a `Declass` event the two runs' traces may part. `ct_asm` still demands that
  neither run faults, so B3 proves a unary (per-run) invariant alongside the pair relation: each run's state is
  described by some entry's kinds, ranges, defined flags and slots, whatever the taint. The declassify rule above is
  sound only with that proof.

## 7. Seeding a root (`ctasm::seed`)

- **Labels.** For root `insts[i]` of dump `m` under policy `pol`, the secret parameters are those
  `ctmir::pipeline::declared(m, pol, i)` marks: the `ct::secret` attributes or a `label` line, exactly what
  ct-check's `root_ok` requires to be secret (CTASM-R12).
- **ABI.** The pass mode per parameter (`Ignore`, `Direct`, `Pair`, `Indirect`) and the return's (`Ignore`,
  `Direct`, `Pair`, `Indirect`, the last meaning sret in `rdi`, or `Cast`) come from rustc's own `FnAbi` of the instance. The
  symbol comes from rustc's mangled name of the instance. Both are delivered through ct-dump, the MIR channel
  (premise iv). `tools/ct-driver/src/dump.rs` emits `fn_abi` and `mangled` per instance (Task A8; `ctasm::seed_abi`
  maps them to these modes), which changes the content of TRUSTED rows "CT front end: the MIR dump" and "CT front end: the JSON and
  schema specs". That is proposal P1 to the coordinator (§13): the premise list does not grow, but those rows' text
  does. The rejected alternative is transcribing rustc's Rust-ABI rule from the dumped layouts: that would make the
  rule our trusted statement about an unspecified ABI, where the FnAbi is rustc's own.
- **Registers.** The x86-64 psABI integer sequence `rdi, rsi, rdx, rcx, r8, r9`, then stack slots
  `[rsp+8], [rsp+16], ..`, is assigned in pass-mode order:
  - an sret pointer first;
  - `Pair` takes two;
  - `Ignore` takes none.

  A return in `Cast` mode (COORD-CT15) is accepted only for an integer-class `CastTarget` (no prefix registers, one
  uniform `Integer` unit, no `pad_i32`) of at most 16 bytes: rustc returns its bytes in `rax`, then `rdx`
  (`seed_abi::ret_abi`). It takes no argument word and seeds nothing: the claim (§10) is about the leak trace, so no
  part of the judge reads the return registers' taint, and the return's labels are ct-check's MIR-level obligation.
  A parameter in `Cast` mode, a `Cast` of a float or vector class, with a prefix, or wider than 16 bytes, and any
  other mode, is rejected.
- **Views.** A `&T`/`&mut T` parameter gives view `k`:
  - its pointer is `Pub`, of kind `Ptr(view k)`;
  - its length is `size_of::<T>()` from the dumped layout (`RefSized`), or, for a slice `&[T]` or a `&str`
    (`RefElems { elem_size }`, `elem_size = size_of::<T>()` from the dumped layout, 1 for `str`), `count * elem_size`
    bytes, where `count` is the `Pair`'s second word, `Pub` and an entry symbol (COORD-CT12). A slice's stride is its
    element's size and Rust keeps `count * elem_size <= isize::MAX`; `elem_size` must be at least 1 (a slice of
    zero-sized elements is refused). The byte slice of the first cut is the case `elem_size` 1. The count word is seeded
    as a public number at most the view's byte length (`count <= count * elem_size`);
  - its bytes are `Sec` iff the parameter is declared secret;
  - it is writable iff `&mut`.

  The sret pointer is a writable view of the return's size.
- **Conservative seeds.** Everything else is `Sec`:
  - every register not assigned above, including the callee-saved ones (the caller's data);
  - the upper lanes of a scalar narrower than 8 bytes;
  - every flag, set to `Undef`;
  - every XMM register;
  - all memory outside views, the image and the root's own stack frame.

  Only the `Pub` seeds carry soundness, and each comes from rustc's FnAbi plus a declared-public label. `rsp`, the
  return address `[rsp]` and the load base are `Pub`.
- **Linkage.** A root's symbol must be `STB_GLOBAL`, `STV_DEFAULT`, `STT_FUNC`, defined once in `.symtab`
  (CTASM-R11). Only a default-visibility global left LLVM no licence to rewrite its signature (dead-argument
  elimination and argument promotion touch internal linkage only). So the FnAbi is the machine ABI. This needs
  `ct_eq32` and `rsa_pss_sign_inner` to become `pub`. A hidden global becomes `LOCAL` in the linked file and is
  refused: `scalar_mult_ct` is `GLOBAL HIDDEN` in its unit and `LOCAL` in `server`.

## 8. Calls, imports, declassify, panics

- **Direct calls and GOT calls.** A `call rel32`, a `call *disp(%rip)` through a RELRO slot with a `RELATIVE`
  relocation, or a call through a register holding `Code(a)` is followed into the callee. The callee's frame lives
  in the same stack coordinates (`rsp` offsets from the root's entry are exact: no `alloca`, no realignment). Its
  analysis is keyed by `(callee, abstract entry state)` and memoised. The callee's exit state flows to the return
  point. This is context-sensitive, like inlining the analysis (CTASM-R8). Recursion, reaching a callee already on
  the analysis stack, is rejected. None is measured.
- **Imports.** A call through a `GLOB_DAT`/`JUMP_SLOT` slot or the PLT, reachable on a path that can complete, is a
  reject (CTASM-R9). libc's code is not in the image and no premise covers its leakage. P-OS 3.3 is the allocator's
  functional contract, not its timing, and the owner rejected an allocator-history premise (CTP6-R3, carryover
  `sc-ct-taint-addr`). Today 9 roots reach `memcpy` and 5 reach the allocator. CTASM-R17 and R18 remove both.
- **Terminal calls** (CTASM-R10). A call to a std entry point on the spec list `terminal_paths` ends the run in
  `Halt`:
  - `core::panicking::{panic, panic_fmt, panic_bounds_check, panic_nounwind, panic_cannot_unwind,
    panic_in_cleanup}`;
  - `core::slice::index::slice_index_fail`;
  - `core::option::unwrap_failed`, `core::result::unwrap_failed`;
  - `alloc::raw_vec::handle_error`, `alloc::alloc::handle_alloc_error`.

  Each is `-> !` in std. A symbol is matched by its v0 path with crate disambiguators ignored (`ctasm::elf::v0_path`,
  a small spec of the v0 grammar's `N`/`C`/`I` productions). The claim covers each run up to its first terminal
  call. ctmir's `ct_runs` likewise constrains completed runs only. Reaching a terminal call is governed by the branch
  rule, so two public-equal runs halt at the same step.
- **Declassify** (CTASM-R13). Each `<crate>::ct::declassify` shim becomes `#[inline(never)]` and is used only at
  integer or `bool` types (the 10 call sites today: `bool` and `u64`). At a call to one, the checker:
  1. checks that the callee's decoded body is a register copy from the first argument's lanes to `rax`'s, then
     `ret`, so `rax_out == rdi_in` on the type's width;
  2. emits `Declass(rax)`;
  3. sets `rax`'s type-width lanes `Pub`.

  The theorem allows traces to part at two different `Declass` events, exactly as ctmir's `diverge` does. Every
  declassify site keeps its `ct-declassify:` TRUSTED row.

## 9. Loops

Loops are handled by the fixpoint of §6.3: joins, widening at loop heads, guard refinement and fuel. A loop whose
exit compare reads a `Sec` flag fails (branch rule). A loop whose counter range cannot be bounded leaves its indexed
accesses unbounded. That fails view safety, and the root is rejected with the `pc`. The plan's measurement task
records every reject on the current build before any domain change.

## 10. The theorem

For a root `r` with `asm-root <path> ok stack=<d>`:

```
ct_asm(img, r, seed, d) :=
  forall b, s1, s2, n.
    entry_ok(img, b, r, seed, d, s1) && entry_ok(img, b, r, seed, d, s2) && pub_eq(seed, s1, s2) ==>
      same_obs(run_root(img_at(img, b), s1, n), run_root(img_at(img, b), s2, n))
same_obs(x, y) := x.trace == y.trace && x.outcome_kind == y.outcome_kind
               || parts_at_declass(x.trace, y.trace)
```

The hypotheses of `entry_ok` mirror ctmir's `wt_args`, and `pub_eq` mirrors `pub_agree`:
- **H1.** `rip` is the root's symbol value plus `b`. `(rsp + 8) % 16 == 0`. `[rsp]` holds the return address, which
  lies in the image and outside every analysed function.
- **H2.** The stack `[rsp - d, rsp + 8 + 8·stack_args)` is mapped and writable and disjoint from every view and from
  the image (P-OS 2: a sufficient stack).
- **H3.** Each view `[p_k, p_k + len_k)` is mapped (writable for `&mut`). Each `&mut` view is disjoint from every
  other view, which is Rust's aliasing at the call. Views do not overlap the image's writable parts.
- **H4.** Memory holds the image as loaded at `b`, per §5.1.
- **H5** (`pub_eq`). The two states agree on `rsp`, `rip` and `[rsp]`, on every `Pub`-seeded register lane, on
  every view's pointer and length, and on every public view's bytes. Pointer values are public inputs, as in
  ct-verif. Where a caller's buffers sit is the caller's leakage.
- **H6.** No other writer touches the run's memory. The server's event loop is single-threaded, and other processes
  are excluded by P-OS 1.

`asm_report_sound(elf, dump, manifests, out)` holds when:
- the ELF bytes are `elf_image` of one image;
- the dump decodes (ctmir's statement) to `m` and the manifests to `pol` (ctmir's `policy_of`);
- every `asm-root <path> ok stack=<d>` line names a root `i` of `pol` with symbol and seed from §7, and
  `ct_asm(img, r, seed, d)` holds;
- every `asm-root <path> absent` line names a root with `#[inline(never)]` in its dumped attributes and no symbol
  with its mangled name in the image.

`pipeline` ensures `Ok(out) ==> asm_report_sound(..)`. The soundness lemma (`judge::theorem_cert_ct`:
`cert_ok ==> ct_asm`) is proved once, by lockstep induction on `n` over a relation of concrete pairs to the
certificate: equal where `Pub`, equal kinds and ranges, inside regions.

**Not stated.** Output agreement. ctmir's `ct_mir` proves that public outputs agree over MIR, and rustc's
correctness carries outputs (a functional property) to the binary. CT-ASM adds only what codegen can break: the
trace (CTASM-R14).

**Scope.** The roots and everything their code reaches in the image: the same set ct-check's CT theorem covers. Code
that the MIR secret-reach check lets a secret pass through outside roots (its excludes and the callers of `ret=s`
roots) is not covered at the binary level. That is the same residual the TRUSTED "CT check scope" row carries for
MIR. The seed interface takes any function with labels, so the reach check's verdicts can become CT-ASM roots later
(carryover `sc-ct-asm` text).

## 11. What stays trusted, against the premise list

| Item | Premise it falls under | Change |
|---|---|---|
| `ctasm::elf` (ELF64 and loading spec), `ctasm::decode::encodes`, `ctasm::sem`, the psABI register sequence | (v) specs as the claim's statement: transcriptions of the ELF gABI, Intel SDM and psABI | new spec fns under an existing premise; listed in TRUSTED's CT front-end rows when CT-ASM lands |
| `ctasm::doit`, the leakage events | (v) for the statement; P-CPU for its truth on this CPU (DOIT list, DOITM caveat, caches beyond addresses, speculation, frequency) | P-CPU narrows from "the compiler and CPU preserve MIR-level CT" to "the CPU's timing depends only on the leakage events" |
| `terminal_paths` | (v): the claim's scope is runs up to a std `-> !` entry | new spec |
| rustc's FnAbi and mangled names via ct-dump | (iv) the MIR channel | row content grows (proposal P1) |
| `ct-front`'s `asm=` mode | the existing ct-front row (I/O only) | no new shell |
| linking (`cc`/`ld` as rustc invokes them), std's `-> !` | rustc correct (the guarantee's own premise) | none |
| the loader applying `RELATIVE` relocations and RELRO | P-OS 2 | none |

The premise list does not grow. What leaves TRUSTED when CT-ASM lands:
- the compiler half of "Compiler and CPU preserve MIR-level CT": LLVM inlining, branches, tables;
- the digest gate's trust in hand reads;
- the audit's coverage tiers.

## 12. Retirements

| ct-binary piece | Fate |
|---|---|
| `docs/crypto-binary-digests.txt` and the digest diff, U/X/I lines, the commit tripwire | retired when the `asm=` gate is green in verify.sh: change detection has no use once every build is checked |
| `scripts/ct-structure.sh` rules (`body`, `calls`, `straight`, `callers`, `nojcc-between`, `out`) | retired: the theorem covers every root's closure, and the rules covered a few fns |
| `tools/ct-binary-shape.txt`, the per-function shape (instruction count, each `jcc` with its flag producer) phase-sc-ctshape added after this design's base | retired with the digests: a shape detects change, the theorem decides leaks |
| `scripts/ct-inline-lint.sh` | retired: `#[inline(never)]` on every root is read from the dump by the verified pipeline (CTASM-R11) |
| `docs/crypto-binary-audit.md`'s hand-read tiers and Gate records | frozen as history; no new records |
| the env refusal and source stamp of `ct-binary.sh` | kept, moved into the ct-check step that runs `asm=` (same shipped build) |
| dudect timing tests | kept as sanity evidence, unchanged (no guarantee) |

## 13. Rulings

- **CTASM-R1.** The object of the claim is each linked ELF executable that the shipped build writes (`server` today,
  shell's at the cutover), not the rlib units. That is what the loader maps (P-OS 2), and it already holds every
  cross-crate inlining. Binsec/Rel and CT-Wasm analyse the artifact that runs, too.
- **CTASM-R2.** The decoder spec is a forward encoding relation per SDM row, with a proved decoder and a proved
  unambiguity lemma (RockSalt). The subset is exactly the measured groups plus `rep movs`/`stos`, and anything else
  fails closed. Decoding is recursive descent from roots, never a linear sweep, so landing pads and padding are
  never decoded.
- **CTASM-R3.** Memory is flat and leaks raw addresses. Accesses are proved inside a view, the stack frame or a
  readable segment. There is no block model and no safety hypothesis beyond the entry facts H1-H6. This rejects a
  CompCert-style block model, which would need an allocator-identity premise or leak block ids instead of addresses.
- **CTASM-R4.** The leakage model is ct-verif's (pc, addresses, variable-time operands), with Intel's DOIT list as
  the variable-time table.
- **CTASM-R5.** Taint is per byte lane for GPRs and XMM registers and per flag for flags. An undefined flag is
  `Undef`, and reading it fails.
- **CTASM-R6.** The value domain is kind × interval × one strict symbolic upper bound (pentagons), with
  value-set-analysis regions.
- **CTASM-R7.** Exec inference with fuel produces a certificate, and a verified checker validates it. The soundness
  proof is about the checker.
- **CTASM-R8.** Calls get context-sensitive re-analysis in root stack coordinates, memoised by abstract entry state.
  Indirect transfers go only to `Code` constants. Recursion is a reject.
- **CTASM-R9.** No summaries of external code. An import call on a completing path is a reject.
- **CTASM-R10.** A call to a std `-> !` entry point from the spec list `terminal_paths`, matched by v0 path, ends the
  run (`Halt`).
- **CTASM-R11.** Every root carries `#[inline(never)]`, read from the dump by the verified pipeline, and is
  `GLOBAL DEFAULT FUNC` once in the image, or absent. A root symbol with a `.llvm.`/`.specialized.` variant is a
  reject.
- **CTASM-R12.** Labels come from ctmir's verified decode and policy (`declared`), the ABI and symbol from rustc's
  FnAbi and mangled name through ct-dump (proposal P1), and registers from the psABI sequence. Every seed that is
  not public by those is `Sec`.
- **CTASM-R13.** Declassify shims are `#[inline(never)]`, take integer or `bool` types, and have their bodies
  checked. Each call emits `Declass`, and traces may part there.
- **CTASM-R14.** The theorem is lockstep trace equality modulo declassify. Output agreement is left to ct-check
  plus rustc.
- **CTASM-R15.** It runs as `ct-front asm=<elf>`, in ct-check.sh, on the dumps ct-check already writes. No new I/O
  shell.
- **CTASM-R16.** Retirements as §12, applied when the gate is green on every root.
- **CTASM-R17.** Roots allocate nothing. A root returning `Vec` becomes an `_into(.., out: &mut [u8])` root, with an
  allocating wrapper outside the root scope that sizes the buffer from public lengths. This is rule 7's "memory
  reserved up front", and it matches BoringSSL's and RustCrypto's `*_into`/in-place APIs.
- **CTASM-R18.** `memcpy`/`memmove`/`memset`/`memcmp`/`bcmp` resolve inside the image, from compiler-builtins' Rust
  implementations (`-Zbuild-std=std,panic_unwind` with `-Zbuild-std-features=compiler-builtins-mem` in
  `.cargo/shipped.toml`). They are then decoded and checked like any code, and their correctness is the compiler
  runtime's (rustc's premise), not glibc's. The rejected alternatives:
  - analysing libc.so's IFUNC variants: AVX-512 decoding, and the code differs per host;
  - a static musl target: a different target, allocator and libc crate for the whole server.

  The build task is a measured spike. If `nm -u server` still lists a mem* symbol, or build-std breaks the shipped
  flags, the task stops BLOCKED with the evidence, and the coordinator picks between the alternatives.
- **CTASM-R19.** The scope is the roots' closure, as ct-check's CT theorem. The reach check's non-root secret paths
  stay a residual of the "CT check scope" row.
- **CTASM-R20.** Every executable in `target/ct-binary/release/` is analysed. A root must be `ok` in each executable
  holding its symbol, and `absent` lines must hold in all of them.
- **CTASM-R21.** SSE2 is the only vector extension. VEX/EVEX is a reject. The shipped build sets no `target-cpu`.
- **CTASM-R22.** Flags are three-valued (`Pub`/`Sec`/`Undef`). `mul`, `imul`, `bt` and shifts set the SDM's undefined
  flags `Undef`. `bt` on a secret bit makes CF `Sec`, which is how the fixture fails: `jae` reads a `Sec` CF.
- **CTASM-R23.** ctasm is an analyser, like ctcore and ctmir, for the acceptance gate (`tools/acceptance.py`
  ANALYSERS). Its `Err` is a fail-closed refusal, not an RFC error path, and its guarantee is `asm_report_sound` over
  what it accepts; an `allowed_*err` clause there would be vacuous (the Task 16 ruling of 2026-12-01).

### Proposals for the coordinator

- **P1.** Extend ct-dump to emit each root instance's FnAbi and mangled name. That extends `ctmir::mir`/`schema`
  (the "JSON and schema specs" row) and `tools/ct-driver/src/dump.rs` (the "MIR dump" row). This is a change to
  trusted rows' content, not a new premise.
- **P2.** At CT-ASM's landing, the TRUSTED row "Compiler and CPU preserve MIR-level CT" is split. Its compiler half
  closes. Its CPU half becomes "the CPU's timing depends only on the `ctasm::leak` events (DOIT with DOITM; no cache,
  speculation or frequency channel beyond addresses)" under P-CPU. Until then, the row only names the plan (done in
  this phase).

## 14. Source and build changes the plan needs (outside `crates/ctasm`)

| Change | Owner files | Why |
|---|---|---|
| `#[inline(never)]` and `pub` on every manifest root; `pub` on `ct_eq32`, `rsa_pss_sign_inner` | crypto, tls, quic, quictls, shell | R11 |
| `declassify` shims `#[inline(never)]`, integer types only | `crates/crypto/src/ct.rs` and each glue crate's `ct` | R13 |
| `_into` roots for `hkdf_expand`, `hkdf_expand_label`, `packet_keys`, `seal_ct`, `open_ct` (and RSA's signer) with allocating non-root wrappers | crypto, tls, quictls, quic | R17 |
| `-Zbuild-std` with `compiler-builtins-mem` in the shipped flags | `.cargo/shipped.toml`, `scripts/ct-lib.sh` | R18 |
| ct-dump: FnAbi and mangled names | `tools/ct-driver/src/dump.rs`, `crates/ctmir/src/{mir,schema}.rs` | R12, P1 |
| `ct-front asm=` | `tools/ct-front/src/main.rs` | R15 |
| ct-check.sh runs `asm=` and fails on any reject; the retirements | `scripts/ct-check.sh`, `scripts/ct-binary.sh`, `scripts/verify.sh`, gate-demos | R15, R16 |

Each of these moves digests. ct-binary stays the gate until the `asm=` gate replaces it in the same commit.
