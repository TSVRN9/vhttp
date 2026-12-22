# x86 model: tasks

One row is one session and one `docs/carryovers.tsv` id; the design is `docs/x86/design.md`. The contract of a task is
the signature, `requires`/`ensures` and doc comment of each fn marked `// SC-STUB: <id>` in its module.

**Rules**
- A session edits its own module, its own carryover row and nothing else in `crates/x86`. A task that outgrows its file
  adds `crates/x86/src/<module>_*.rs` and one `pub mod` line in `lib.rs`.
- The signatures are frozen. A contract that cannot be met, or that states the wrong thing, is reported, not edited.
- Filling a spec stub is writing the CPU's specification: each clause cites the SDM Vol. 2 page it transcribes. A form
  with no source to cite stays refused (`None`).
- "ctasm" is `origin/phase-sc-ctasm` at 18ce0032, directory `crates/ctasm/src/`. Move bodies, do not retype them.
- Counts are instructions in the binary of design §10. They set priorities inside a task, not its end. Section 9 of
  `docs/x86/inventory.md` lists every operand form a group must decode.
- `str` and `atomic` occur only in std and in `compiler-builtins`: do them last.
- `MState` has a field `df` that ctasm's has not: write moved literals as `MState { .., ..s }`.

**Every instruction group fills four stubs**: `dec_G` and `exec_G` (spec), `dec_G_x` (right when it answers) and `exec_G_x`
(equal to the spec). Done means: no marker left, every form of the group in the binary decodes, `scripts/quick.sh x86` ok.

## Status

Filled on `phase-x86-fill`: `prim`, `xstate`, the nine groups, `elf`, `sys`, and `entry_rel`/`exit_rel` of `abi`. The
differential test and the decoding of the shipped `.text` are `crates/x86/tests/diff.rs` and `decode_all.rs`. `mem` is proved, `check_mem` included.

Done on `phase-x86-rt` (`docs/x86/runtime.md`): `rt` and `doit`. The static executable imports nothing; the allocator, the system-call
wrappers and `_start` are proved on their bytes; `crates/x86/tests/image.rs` runs `check_mem`, `check_alloc`, `check_sys` and `check_boot` on it.
The std build is still the default.

Open: `eff`, `tv`.

Findings on the frozen contracts, reported and not edited:
- The dump has layouts only for the types of constants and what they hold; a tuple, struct or enum without one is refused.
- `sys_post` of `exit_group` lets the run go on, so the image needs a UD2 after that SYSCALL. `tv_exit::check_exits` now finds every SYSCALL
  of a piece of code, at any byte offset, and lists those no UD2 follows; after the others a run with 231 in rax faults (`lemma_stops`). The gate
  (`cl-x86-land`) must call it on every executable segment and accept no address but the general wrapper's (`rt_sys6`), whose callers must then
  be shown never to pass 231: that is the `eff` rows' part.
- `sys_post` of `exit_group` lets the run go on, so the image needs a UD2 after that SYSCALL. The runtime has one, and `rt_sys::check_sys` checks for it.
- `sys` has no row for mprotect, without which a position-independent image cannot become `loaded` (RELRO). The static image
  is therefore linked for fixed addresses and needs none (`docs/x86/runtime.md` §4).

- `abi` says of a `bool` argument that its low byte is 0 or 1. rustc's callees rely on more: LLVM's `zeroext` makes the caller clear bits 8 to 31
  (`loader::load::dershape::mask64` is `mov eax, edi; neg rax`). The entry relation may promise it once every CALL checks it.

## Order

1. `prim` and `xstate` first: every `dec_*_x` calls the one and every `exec_*_x` the other. The spec halves of the groups do
   not wait for them.
2. In parallel: the nine groups, `elf`, `sys`, `abi`; `rt` beside them.
   `mem` after `prim`, `mov`, `alu`, `ctl` and, if it copies by XMM, `sse`.
3. `diff`, one group at a time as it lands.
4. `tv`, once `abi` is filled. Its first step is an interface of its own (below).
5. `mir` can start at once, in `crates/ctmir`; `live` after `tv`'s interface; `land` last.

## Model

| Id | Module | Scope | Count | Source in ctasm (lines) |
|---|---|---|---|---|
| cl-x86-prim | `prim.rs` | exec twins of prefixes, ModRM/SIB, immediates; the specs are filled | all | `decode_core.rs` (552); add LOCK and FS |
| cl-x86-xstate | `xops.rs` | trait `XOps` implemented for `Ops`: exec twins of `ea`, `read_mem`, `write_mem`, `read_opnd`, `write_opnd`, the flag functions, `cond` | all | none |
| cl-x86-alu | `grp_alu.rs` | ADD OR ADC SBB AND SUB XOR CMP TEST | 35,276 | `sem_alu.rs` (102), `decode_alu.rs` (330) |
| cl-x86-mov | `grp_mov.rs` | MOV MOVZX MOVSX MOVSXD MOVABS LEA XCHG; FS loads | 85,603 | `sem_mov.rs` (66), `decode_mov.rs` (508) |
| cl-x86-ctl | `grp_ctl.rs` | PUSH POP CALL JMP Jcc RET UD2 SYSCALL NOP PAUSE ENDBR64 | 60,447 | `sem_ctl.rs` (117), `decode_ctl.rs` (467), `decode_call.rs` (99) |
| cl-x86-shift | `grp_shift.rs` | SHL SHR SAR ROL ROR RCL RCR SHLD SHRD | 3,232 | `sem_shift.rs` (74), `decode_shift.rs` (309), shift helpers of `sem_core.rs` |
| cl-x86-arith | `grp_arith.rs` | INC DEC NEG NOT BSWAP MUL IMUL DIV IDIV; new: CBW CWDE CDQE CWD CDQ CQO | 3,340 | `sem_arith.rs` (107), `decode_arith.rs` (467) |
| cl-x86-flag | `grp_flag.rs` | SETcc CMOVcc BT BTS BTR BTC; new: BSF BSR TZCNT | 3,422 | `sem_flag.rs` (147), `decode_flag.rs` (292) |
| cl-x86-sse | `grp_sse.rs` | the XMM moves, logic, integer lanes, shuffles, shifts; the last row of `isa::Sse` is new | 10,573 | `sem_sse.rs` (303), `decode_sse.rs` (388) |
| cl-x86-str | `grp_str.rs` | REP MOVS, REP STOS in both directions, CLD, STD | 48 | `sem_str.rs` (89), `decode_str.rs` (168) |
| cl-x86-atomic | `grp_atomic.rs` | LOCK with INC DEC XADD CMPXCHG and the ALU forms | 93 | none; reuse `grp_alu`'s and `grp_arith`'s effects |
| cl-x86-elf | `elf.rs` | ELF reader and its spec, `loaded`, `code_of` | 1 file | `elf.rs` (881), `elf_v0.rs` (98) |

Notes:
- **mov**: XCHG with memory locks by itself (SDM Vol. 2, XCHG); in one thread that changes nothing. Bytes through
  `byte_opnd` for AH, CH, DH, BH (61 uses).
- **arith**: `F6`/`F7` with /0 or /1 is TEST and goes to `alu` (`decode::fam`). DIV faults on zero and on overflow.
- **Prefixes**: std has MOV with redundant 66 prefixes and REX.W, which decides the width (SDM Vol. 2 §2.2.1.2).
- **atomic**: a failed CMPXCHG still writes the old value back (SDM Vol. 2, CMPXCHG), so it leaks a `Wr` either way.
- **leak.rs**: the group that adds a form reads it against Intel's list and changes its row there from `false` if the
  list names it. This is the one shared file. Take one row per change, and quote the list's mnemonic.
- **sse**: more than one session's work if the new row is included; split by `isa::Sse` lines into `grp_sse_*.rs`.

## Claim

| Id | Module | Contract | Needs |
|---|---|---|---|
| cl-x86-mem | `mem.rs` | our own `memcpy`, `memmove`, `memset`, `bcmp`: `mem_code`, `mem_leak`, `check_mem`; the contracts `mem_pre`, `mem_post`, `mem_row` are written | groups `mov`, `alu`, `ctl`, `loaded` |
| cl-x86-sys | `sys.rs` | `sys_pre`, `sys_post`, `sys_args`, `io_abs` for each system call of design §6; each `sys_post` satisfiable from `sys_pre` | |
| cl-x86-abi | `abi.rs`, `eff.rs` | `entry_rel`, `exit_rel`, and with a heap `eff_entry`, `eff_exit`: value representation of `ctcore::sem::Val` at rustc's layouts, pass modes, disjointness, frame | pass modes and layouts in the dump |
| cl-x86-tv | `tv.rs` | `check_table`, `check_cert`, `leak_o`, `lemma_table_sound` | the model, `abi`, `mem`'s contracts |

**`mem`**: the code goes into the image by `global_asm!`; its source is not trusted, since `check_mem` reads the image. No
REP STOS, no early exit in `bcmp`, no stack use. Copy 16 bytes at a time with MOVUPS and the rest by bytes, or simpler; a
benchmark against glibc's on 1,200-byte datagrams goes into the report.

**`tv`**: the interface and the checker for `fn_refines` rows are in place (design §8). Left, each a module of its own:

| Work | Files | Needs |
|---|---|---|
| CALL to another row, direct and through a GOT slot: done for callees with a scalar result that write through no reference | `tv_step_call.rs`, `tv_callee.rs`, `tv_call.rs`; `tv_run.rs`, `tv_kont.rs`, `tv_same.rs` | |
| CALL: regions that are a part of the caller's or lie on its stack, exclusive regions, aggregate results, tail jumps, `mem`'s routines | the same | the shapes of phase-x86-tvtypes |
| results and parameters that are tuples, structs, enums; the indirect result area | `tv_entry.rs`, `tv_mx.rs`, `tv_mir*.rs` | layouts in the dump (design §8.2) |
| jump tables and constants of the image: done | `tv_rom.rs`, `tv_step_ro.rs`, `tv_case.rs`, `tv_lows.rs` | |
| ADC, SBB, SAR, 128-bit MIR integers, MUL | done (design §8.4) | |
| SSE as pairs of terms | done for whole words; lanes stay refused (design §8.3) | the shipped flags, below |
| DIV: a term operation, the fact that the divisor is not 0, LLVM's multiplication for `/` by other constants; `u128` shifts by a variable | `tv_term.rs`, a `tv_step_div.rs`, `tv_mir_div.rs`, `tv_wide.rs` | |
| `&mut` parameters and stores outside the stack | interface in `tv_mem.rs`, `tv_shape.rs`; the stores and `ret_ok` | |
| `eff` rows | `eff.rs`, `tv.rs` | cl-x86-mir |
| the producer | unverified, outside this crate's proofs | |

**What the checker takes of the shipped `.text`** (`tests/tv_forms.rs` by instruction, every state known, so a refusal is of the form;
`tests/tv_survey.rs` runs the checker). Of the 640 functions of our nine crates, those with accepted forms only, but for CALL, UD2 and indirect
jumps: 318 before ADC, 337 after the 128-bit integers, 578 with SSE moves, 598 now; the first three counts also let every read of the
image's constants pass, which are real since `tv_rom`. In a build without LLVM's vectorisers it is 632, and the other 8 have DIV (2), MOVAPS from
the image (3), SHLD by CL (2, GHASH) and ROL by CL (1). Of the survey's 1,822 functions 7 are accepted; the others stop at the signature (1,047), at the
lack of a MIR body under that name (759), a loop without the producer's cuts (3), an instruction (3), the MIR side (2) or run on both sides
without a match (1).

**MOVAPS from the image** needs the load base to be a multiple of 16, which `elf::loaded` does not say. A page-aligned base, or the fixed one of
`cl-x86-rt`'s static image, would give it; it is a premise of the entry state, so it was not added here.

**The one without a match** is `loader`'s `mask64`: `mov eax, edi; neg rax` reads bits 8 to 31 of a `bool` parameter. LLVM lets a
callee rely on `zeroext` and `signext`: a `bool`, `u8`, `u16`, `i8` or `i16` argument arrives extended to 32 bits. The psABI does not promise it and
`abi.rs` does not say it, so the checker rightly refuses. To accept such rows `abi.rs` has to state the extension for arguments, and then a CALL has to
prove it of the ones it passes.

**The flags of the shipped build** (design §8.3): `-Cno-vectorize-loops -Cno-vectorize-slp` in `.cargo/shipped.toml`, with the audit of the
symbols of `crypto` that change, under binutils 2.47.

**The interface of `tv`'s ends**, for `tv_entry.rs`: a `&mut` parameter or the result area is a region `Rg` with `x: true` (`arg` the parameter's
number, for the result area the parameter count) and `len` `One` for a single int. `en_ok` must give `rgs_ok`, so also that an exclusive region is
writable, off the return address and apart from every other. Initial slots are terms over `Rho::mem`, the entry's memory there. `En::ends` names
the result's shape and one `Mu` per `&mut` parameter; `ex_ok` then has `ends_ok` to derive `exit_rel` from. `SV::Sel` is a value that depends on a term
(an enum parameter's variant), `SV::Upd` an array with one element replaced. `tv_entry` sets neither regions with `x` nor `ends` yet, and
`tv_mx::ret_ok` refuses non-empty `ends`.

## Around the model

| Id | Work | Done when |
|---|---|---|
| cl-x86-diff | differential test: each form's bytes run natively and through `step_x` on random and edge states; flags the model calls undefined are skipped. Also: decode all of the shipped `.text` | every `Instr` form covered, under a minute, in `scripts/verify.sh` |
| cl-x86-mir (interface and semantics written, `mir.md`; proofs and measurement open) | `eff::eff_run`: `ctmir::sem` with an environment and a heap, for the whole program: raw pointers, heap graphs, trait objects, drop glue, bodies of `core` and `alloc` | the stub is filled; every function reachable from `main` outside panic paths has a MIR body in its subset |
| cl-x86-rt (done beside the std build: `runtime.md`; its boundary is §6 there) | the static executable without libc (design D8): `_start`, system-call wrappers, allocator, panic handler, `crates/os`'s part without std, `core` and `alloc` built from source | `nm -uD` lists nothing; the server passes its interop and load tests; a contract for the allocator's entry points like `mem`'s, given to `tv` |
| cl-x86-doit | the constant-time mode DOITM (design D9): the forms SETDOITM and RDDOITM, one state bit, the check in `_start` | start-up proves the mode on, at start-up, when RDDOITM reads 1; P-CPU's condition covers the rest of the run, and the server logs the reading |
| cl-x86-live | checking and proving `eff_refines` for functions that loop for ever: a measure between exchanges | `check_table` accepts `main`'s row |
| cl-x86-land | the producer, the gate on the shipped executable, the `TRUSTED.md` rows of design §12 with P-CPU's DOITM condition (D9), ctasm moved onto this crate | gate in `scripts/verify.sh`; rows changed by the merge |

**`scripts/verify.sh`** needs `docs/x86/verify-wiring.patch` (`git apply` it at the root): `cl-x86-diff` could not touch files outside this crate.
It gives the tests the shipped build (`decode_all` its whole `.text`, the `tv` tests their rows; `diff` runs with them already) and adds this
crate's lines to `test-floor.txt`, `proof-uncalled.txt` and `wallclock-allow.txt`, without which `verify.sh` fails. It was tested gate by gate, not by a
whole `verify.sh`. The three SC-STUBs in `eff.rs` still stop `verify.sh` until `cl-x86-mir` and `cl-x86-abi` fill them.

## Imports still in the binary

The static executable of `cl-x86-rt` has none of these; the std build, still the default, has them all. None gets an accepted
contract. The list is that of `docs/x86/inventory.md` §6.

| Imports | Leaves by |
|---|---|
| `memcpy`, `memmove`, `memset`, `bcmp` | our routines, proved (`mem.rs`) |
| `strlen` | gone with std's C strings |
| `malloc`, `calloc`, `realloc`, `free`, `posix_memalign` | our allocator over `mmap`, with rows |
| `recvfrom`, `sendto`, `poll`, `socket`, `bind`, `setsockopt`, `clock_gettime`, `read`, `open64`, `close`, `fstat64`, `write`, `syscall` | our wrappers of SYSCALL, with rows; `sys.rs` has the kernel's side |
| `mmap64`, `munmap` | the allocator's own system calls |
| `__libc_start_main`, `__cxa_finalize`, `__gmon_start__`, `_ITM_*`, `exit`, `abort`, `getauxval`, `sysconf` | our `_start` and exit |
| `sigaction`, `sigaltstack`, `signal`, `mprotect`, `pause`, `pthread_*`, `gettid`, `__cxa_thread_atexit_impl`, `__errno_location` | gone with std: one thread, no handler, a checked stack bound |
| `_Unwind_*`, `dl_iterate_phdr` | gone with `panic = "abort"` |
| `dup`, `fcntl`, `lseek64`, `stat64`, `statx`, `readlink`, `realpath`, `getcwd`, `getenv`, `writev`, `__xpg_strerror_r` | gone with std's files, environment and backtraces |
