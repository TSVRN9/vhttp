# x86-64 model and binary refinement: design

Phase `cl-x86` (owner, 2026-12-22). Goal: the guarantee reaches the shipped machine code, so that rustc's backend, LLVM
and the linker are no longer trusted for the program's behaviour or its constant time. Target: premise P-CPU and the
`TRUSTED.md` row "Compiler and CPU preserve MIR-level CT". Interface: `crates/x86`. Tasks: `docs/x86/tasks.md`.

## 1. Summary

- **Method: translation validation.** An untrusted tool proposes, per function, a certificate that relates its MIR to its
  machine code. A checker written and proved in Verus accepts it or not. LLVM stays, untrusted (§9 has the comparison).
- **Claim** (`refine::fn_refines`), for functions without effects: every run the MIR completes, the machine code completes
  with the same result; with a leakage function, its trace depends only on the MIR trace and public addresses.
- **Constant time carries over** by `refine::theorem_carry_ct`, which is proved today from `fn_refines` and
  `ctmir::pipeline::ct_mir`. Everything it rests on below that is an open stub.
- **Size of the job**: 202,035 instructions, 105,876 of them in our nine verified crates (§10). The instruction
  semantics are the small part. The checker and the MIR semantics of the whole program are the large ones.
- **The server itself needs more than this**: `main` allocates, talks to the kernel and never returns. Its claim is
  `whole::main_refines` (§7.4), which compares system calls.

## 2. Machine state and memory (`state`, `xstate`)

`MState` is the user-mode state of one thread: `rip`, 16 GPRs (SDM Vol. 1 §3.4.1), 16 XMM registers (§10.2.2), the six
status flags (§3.4.3.1), the direction flag DF (§3.4.3.2), the mapped bytes `mem: Map<u64, u8>` and the writable addresses `wr`.

- **Memory is flat and byte-wise.** A load needs every byte mapped, a store every byte in `wr`; otherwise the step faults.
  Loads and stores may be unaligned; the aligned SSE forms fault on a misaligned address (SDM Vol. 2, MOVAPS, MOVDQA).
- **One thread.** The program starts no other. In one thread a LOCK-prefixed instruction has the effect of the
  same instruction without it (SDM Vol. 3A, "Locked Atomic Operations"), so no memory-ordering model is needed. A second
  thread would end this phase's claim.
- **D1, undefined flags.** A flag the SDM calls undefined is `None`, and reading one faults. The alternative, an arbitrary
  value, would need nondeterministic steps. LLVM does not read them, and a function that did would be rejected.
- **D2, undefined results.** BSF and BSR on zero leave the destination undefined (SDM Vol. 2): that also faults.
  `F3 0F BC` is TZCNT on a CPU with BMI1 and BSF on one without. The model covers both, so the claim has no condition on
  BMI1: it gives only what the two agree on (`grp_flag`).
  - Source zero: TZCNT defines the result, BSF does not, so the step faults.
  - Nonzero source: the same result, but different flags. BSF clears ZF; TZCNT sets it when the result is zero, that is
    when bit 0 of the source is set. So ZF is clear for a nonzero result and undefined for a zero one. BSF leaves CF
    undefined, and both leave OF, SF, AF and PF so: all five are undefined.
- **Not modelled**, because nothing in the subset sets or reads it: MXCSR, x87, YMM/ZMM, segment
  registers other than the FS base, control registers. An instruction that touches one does not decode.
- **DF is state.** STD and CLD set it, REP runs downwards when it is set, and the psABI wants it clear at every call and
  return (`abi::sysv_ret`). `compiler-builtins`' `memmove` copies backwards this way. Ours does not (D7), but a model
  that assumed DF clear would be wrong on any image that holds STD.
- **Signals.** With std gone (§6, D8) nothing installs a handler, so no signal frame is ever pushed on the stack.

`XState` is the exec counterpart: one window of concrete bytes. It serves the differential test (§4) and constant
folding in the checker.

## 3. Instructions and decoder (`isa`, `prim`, `decode`, `grp_*`)

- **AST.** `Instr` is flat: 28 variants over operand, width and sub-operation enums. Each names an SDM Vol. 2
  instruction form. The names are phase ctasm's (§11), so that its proved bodies move without edits.
- **D3, the decoder is a function**, `dec(bytes, address) -> Option<(Instr, length)>`: read the prefixes (SDM Vol. 2
  §2.1.1, §2.2.1), let the opcode pick one group (`fam`, from Appendix A's opcode maps), let that group read the rest. A
  relation with one clause per form, as ctasm has, needs a proof that no two clauses overlap. Here that is by
  construction, which is also what lets groups be written in separate files.
- **D4, refusal is safe.** The exec decoder must be right when it answers and may always refuse: its contract is
  `Some(x) ==> dec == Some(x)`. A missing form costs coverage, never soundness. `None` in the spec makes the step fault.
- **Operands**: ModRM, SIB, displacement and RIP-relative forms (SDM Vol. 2 §2.1.5, §2.2.1), high-byte registers, and the
  FS override for thread-local reads.
- **No byte outside the window counts.** `dec` accepts an instruction only if all of it lies in the bytes it was given.
- **The window.** `step` decodes at most 15 bytes (SDM Vol. 2 §2.3.11), fewer where fetchable memory ends. The checker
  must call `decode` with exactly that window; an instruction in the last 15 bytes of a segment is refused.
- **Coverage.** The groups cover every mnemonic of the measured binary but one: `hlt`, in the C runtime's `_start` after
  a call that does not return. Counts per group are in `docs/x86/tasks.md`.

## 4. Steps and runs (`step`)

- `step` fetches from the state's own memory, decodes, applies the group's `exec_*` and prepends the leakage events. Fetch
  needs a mapped, executable, **non-writable** byte. Code is therefore constant during a run, and a W+X mapping would fault.
- `exec_*` receives a state whose `rip` is already the next instruction's address, as RIP-relative operands and CALL need.
- `run` follows one call from entry to return: `rip` is the return address and `rsp` is 8 above its entry value,
  modulo 2^64 as RET computes it. Unwrapped, `run` could never return from an entry with `rsp = 2^64 - 8`, which `sysv_ret`
  and `mem_pre` admit, so every `asm_row` of `mem` would be false.
- **D5, the environment acts only at SYSCALL.** `Env` answers with a new state. It is universally quantified and
  constrained by `env_ok`: only rax, rcx and r11 change (`sys_ret`), and the call keeps its contract in `sys`. No other
  code outside the image can run: the image has no imports (§6), and a jump out of it faults.
- **The model is tested against the CPU.** Every group has an exec twin (`exec_*_x`) proved equal to its spec. `step_x`
  runs an instruction in the model, the test runs the same bytes natively, and the two states are compared. This plays the
  part for P-CPU that the MIR fuzz test plays for P-MIR. It is evidence, not proof. The twins of the shared operand and
  flag functions (`xops`, task `cl-x86-xstate`) come before the groups, which call them.

## 5. Leakage (`state::Leak`, `leak`)

A step leaks its address (`Pc`), the address and width of each access (`Rd`, `Wr`), and, for an instruction whose latency
may depend on data, its operands (`Vt`). Which instructions those are follows Intel's published list "Data Operand
Independent Timing Instructions": whatever the list does not name leaks its operands, **in full**: all 16 bytes of an
XMM memory source, and the data REP MOVSQ moves. Leaving a form off the list is safe only because of that. The premise is that timing is a
function of this trace.

Two changes to that list, announced in Intel document
[370550-001](https://cdrdv2-public.intel.com/932747/spec-user-doitm-sup-doitm-x86-intel1-932747-0001-20261112.pdf)
§3.1.3, are in the model: a shift by CL leaks its count, because zero may time differently, and REP STOS is off the list.
By §3.1.1-3.1.2 of the same document, CPUs that enumerate the mode "DOITM" give these timings in user code only while it
is on.

**D9, the owner's ruling (2026-12-22, given through the coordinator).** Premise P-CPU gains the condition "the kernel enabled
DOITM, or the CPU does not enumerate it".

- **Start-up still checks the mode where the control exists** (`cl-x86-doit`): it executes SETDOITM and reads the result with
  RDDOITM. Reading 1 proves the mode is on at that moment. For the rest of the run the condition is assumed, here too: the
  model promises nothing of the mode across a system call.
- **Elsewhere the condition is assumed.** Both instructions are NOPs there, and user code cannot see the mode.
- `TRUSTED.md` gets the condition when the model is proved (`cl-x86-land`), not before.

How each event of `ctcore::sem::Event` maps to the machine trace:

| MIR event | Machine events |
|---|---|
| `Cond` | `Vt` of the branch direction and the next `Pc`, or nothing where LLVM emitted CMOV or SETcc |
| `Idx` | `Rd`/`Wr` addresses |
| `DivOps` | `Vt` operands of DIV |
| `Shamt` | `Vt` of the count for a shift by CL; none for a constant count |
| `Range` | the trace of the byte routine called (`mem::mem_leak`: addresses and length), or `Vt` of `rep movs`/`rep stos` |
| `Alloc` | the trace of our allocator's code |
| `Declass` | none; what follows it may depend on its value (§7.3) |
| `Tick`, `Mint` | none: they count cost |

The other direction is what matters: **every machine event must be computable from the MIR trace and the layout**. LLVM may
turn a masked select into a branch on a secret. No `LeakFn` then exists, and the row fails. That is the case the present
`TRUSTED.md` row leaves to a manual read.

Beyond the model, as today: speculation, frequency scaling, port contention and cache state beyond addresses.

## 6. The executable and its boundary (`elf`, `mem`, `sys`)

`read_elf` parses the final linked ELF64 file, so the linker's output is input and not trusted. `loaded` describes the
process image after relocation: segments with their permissions, relative relocations applied at the load base.

**The rule for this section** (coordinator, 2026-12-22): of the possible designs, take the one that leaves the least
trusted. Today's binary imports 75 symbols from glibc and libgcc. Each is code that runs in the server, that the model does
not see, and that differs from host to host.

- **D7, the byte routines are ours** (`mem`, task `cl-x86-mem`). `memcpy`, `memmove`, `memset` and `bcmp` are built into the
  image as our own code, covered by the model and proved. LLVM emits calls to them from code whose MIR has none, so
  they cannot be avoided. The verified crates call `memcpy` at 362 sites, `memset` at 14 and `memmove` at 7.
  - **Proved at the machine level.** The four are short fixed instruction sequences. `mem_code` holds their bytes,
    `check_mem` compares them with the image, and the proof runs them in `step::run`. No MIR, raw-pointer semantics,
    compiler or assembler takes part. Written in Rust instead, LLVM could turn a copy loop into a call to `memcpy`.
  - **Contracts.** The copies and the fill are exact, and no other byte changes. `memcpy` admits overlap, which removes a
    precondition every caller would have to meet.
  - **Leakage** is a function of the addresses and the length. `bcmp` has no early exit, and `memset` stores with MOV, since
    REP STOS is off Intel's list and would leak the fill value.
  - A call of `memcmp` or `strlen` has no row, and the static link fails on it. The present binary has six `strlen` calls,
    all in std, which D8 removes.
  - `compiler-builtins`' own versions are not used: they are `asm!` with STD, REP MOVSQ and REP STOS, so they would leak
    the data they move, and MIR has no semantics for them (`ctmir::sem` says `Unsup`).
- **D8, no libc: P-OS is read at the SYSCALL instruction** (accepted by the coordinator as a narrowing; `sys`, tasks `cl-x86-sys` and `cl-x86-rt`). The executable is
  static, and the system calls, the allocator and the start-up code are ours and get rows like all other code. Reading
  P-OS at the C ABI would have added glibc's wrappers, its `malloc` and the dynamic loader to what is trusted.
  - **It is feasible because std is used in one place.** Only `crates/os` (199 lines) uses std's files, sockets, clock and
    environment. The verified crates take only `fmt` and `mem` from it outside tests, which `core` has.
  - **At fixed addresses** (coordinator, 2026-12-22, replacing "position-independent still"). The linker fills in every
    address, so there is nothing to relocate and constants that hold addresses are never writable. That needs no promise about
    mprotect. Address randomisation of the image is lost; `docs/x86/runtime.md` §4 says what that leaves. `_start` is proved
    against `run` from the state the kernel hands over to a `loaded` one.
  - **The clock** is read by the system call, not through the kernel's vDSO, which is code outside the image.
  - **Panics abort**: `panic = "abort"`, with a handler that exits. The unwinder, landing pads and backtrace code go.
  - `core` and `alloc` are built from source (`-Zbuild-std`), so that their MIR is in the dump.
  - **Until `cl-x86-rt` lands** the binary still has imports. `loaded` is false for an image with an import relocation, so
    no row can be accepted on it by mistake: `entry_sat` fails. Model and checker work does not wait: it can use a static
    test image.

  - **No contract of a glibc function is accepted, in any phase.** `docs/x86/tasks.md` lists every import still in the binary
    and the work that removes it.
  - **Problems this avoids.** A libc contract would have to give up all stack below `rsp` and libc's own data at each call,
    and could not express calls back into the image (`__libc_start_main` to `main`, `dl_iterate_phdr`). The kernel does
    neither: `sys_post` keeps every byte but those the call delivers. `_start` calling `main` is code of the image.

What P-OS then says, all at `sys`: `read`, `openat`, `fstat`, `close`, `socket`, `bind`, `setsockopt`, `recvfrom`, `sendto`,
`ppoll`, `clock_gettime`, `getrandom`, `mmap`, `write` and `exit_group`, or fewer. Its item 3, the allocator's contract,
becomes the contract of `mmap`.

## 7. The statement (`abi`, `refine`)

A row of the table is one function. There are three kinds, because no single statement fits all of them.

| Kind | For | Claim |
|---|---|---|
| pure (`Row`, `eff` false) | no allocation, no system call, writes only through its `&mut` arguments: the crypto roots, codecs | `refine::fn_refines`, with or without a `LeakFn` |
| effectful (`Row`, `eff` true) | allocates, writes the heap or makes system calls: most of the server | none yet; the program's is `whole::main_refines` |
| instructions (`asm::Contract`) | no MIR body: the byte routines, start-up, system-call wrappers, the allocator's entry | `asm::asm_row` |

### 7.1 Pure functions

`fn_refines(w, row, f)`: for every environment, layout, well-typed arguments and entry state related by `abi::entry_rel`,
the outcome of `ctmir::sem::mir_run` decides the claim.

- `Done`: the machine code returns in a state related by `abi::exit_rel`, makes no system call, and its trace is `f` of the
  MIR trace when `f` is given.
- `Unsup` cannot happen: the body must be `in_subset`, and `ctmir` proves that such a body is never `Unsup`
  (`sem_subset::theorem_in_subset_no_unsup`).
- `Panic` stands for a panic or undefined behaviour and gives **no claim**. The source proofs exclude both. The report must
  name the proof it relies on for each root.
- `Fuel` asks for more fuel.
- **Not vacuous**: `entry_sat` demands a call that meets the hypotheses and that MIR completes with `Done`.
- `World` is what is compared (image, byte routines, MIR crate dump) and the call policy. `Layout` holds every address the
  trace may depend on.
- **Stack.** `Row.stk` bounds a function's stack with its callees'. The row of `main` compares it with the stack the OS
  gives, which turns the "sufficient stack" of P-OS 2 from an assumption into a check. Recursive functions have no finite
  bound of this form; they need one in terms of their arguments, or to be rewritten as loops.

### 7.2 ABI

Arguments are placed by rustc's pass modes in the registers of the psABI (§3.2.3). The dump has no `FnAbi`, so
`abi_pass.rs` derives the modes from its types and layouts by the rule of rustc 1.98.1 (`rustc_target/src/callconv/mod.rs`);
a type it cannot place is refused. The Rust ABI is not stable, and it need not be:

- **A wrong mode cannot make a false row pass.** The mode is part of the row's hypothesis, `entry_rel`, and of its
  conclusion, `exit_rel`. A row under a wrong mode is a true statement about calls that do not happen, and the code will
  normally not meet it, since it reads its arguments elsewhere.
- **Extension is the caller's obligation.** rustc marks `bool`-like scalars `zeroext`, on which LLVM relies and which the psABI does not promise. `abi_pass::extended`, a clause of `entry_rel`, says that bits 8 to 31
  of such a word are clear: a fact at the callee's entry, and what `tv_zext` checks at each CALL. A caller that does not extend is refused.
- **A caller cannot use such a row.** `tv` must prove `entry_rel` of the callee from the caller's machine state at each
  CALL, by the same `pass_mode`. `tv_callee::enter_row` checks it, register by register. LLVM changes the convention
  of some internal functions (it drops dead arguments, passes `&u64` by value); their rows then fail.
- **No caller is checked for a root.** Exported roots called from C (`main`) follow the psABI itself.

### 7.3 Constant time

`theorem_carry_ct`: `fn_refines` with a leakage function `g` and `ct_mir` give `ct_x86`. Take two calls at one layout, under
one environment, that agree on public arguments, with MIR traces `t1` and `t2`.

- **Each machine trace is `g` of its MIR trace**, the same `g` for both. The machine code therefore leaks nothing that the
  MIR trace does not hold, also in functions that declassify (ECDSA, P-256, GCM). Equal MIR traces give equal machine traces.
- **If `t1` and `t2` part, it is at two different declassified values** (`ct_mir`). Both machine traces then begin with `g` of the
  common part, because `g` must be prefix-monotone (`leak_mono`).
- **What the second point is worth depends on `g`.** The common beginning is as long as `g` makes it. `leak_o` is to emit at each
  cut everything up to that cut, so the order is exact to within one cut. The first point does not depend on this.

A function that allocates has no `LeakFn`: its trace holds addresses the allocator chose, which depend on all earlier
allocations, and the owner has rejected a premise on allocator history (CTP6-R3). The constant-time roots must not allocate
(ctasm's ruling R17).

### 7.4 Functions with effects

`fn_refines` cannot be proved for most of the server. `mir_run` has no environment to answer system calls and no heap, and
`exit_rel` says that no byte outside the frame and the `&mut` arguments changes. The program as a whole is stated in `whole`:

- **The MIR side** is `ctmir::sem_eff` (`mir.md`): byte memory, a heap, and an environment that answers each exchange given those before it.
- **The observable** is the sequence of exchanges with the kernel: call number, scalar arguments and bytes sent; result and
  bytes received (`sys::io_abs`). Calls that only manage memory are left out.
- **The claim** (`same_io`), for any environment that answers as the kernel did: with its objects at some placement, the MIR run makes every exchange the
  machine makes and the machine makes every one of the MIR run's. It needs no return, so it covers a server that loops for ever. After a panic of the MIR run
  the machine may only write to stderr and exit with 101 (`dying`).
- **The placement is chosen for the proof**, after the machine's run. What it may not do is excuse the machine. An earlier version let it: a function at
  address 0 made the MIR run undefined before its first exchange, and a made-up failed allocation ended it in a panic, after which everything was allowed.
  `honest` and `dying` close the two.
- **Not claimed**: leakage, what a panic writes, and anything after undefined behaviour unless `defined` holds (`theorem_exact`).

**No claim per function with effects.** `rt_start` never returns, so the row of a function below it would need a call rule, one environment joined from
those of all calls, and an account of functions that do not return. One simulation of whole configurations needs none of them (`calls.md` §2.1). The memory
of both sides is related by `eff_abi::mem_rep`, on `sem_eff::Mem`; `Val` holds no raw pointer, `Box` or `Vec`, so `abi`'s relations do not do.

- **An object has a place in the machine that is not its MIR address** (`Lie::at`), or none. One number for both fails on ordinary code: rustc passes a moved
  value by the address of the caller's variable and builds a result where the caller wants it, while MIR has both objects alive and apart; and a constant may
  have several copies, or be merged with another. Addresses agree modulo 4096, for code that tests alignment.
- **The allocator** is part of the relation: a live heap object is a live block of `heap::model`, and bytes the allocator may write (`loose`) belong to no other object.
- **MIR's address space is divided**: a heap block's MIR address is computed from its place in the allocator (`mir_at`), from `2^62` up; every other live object
  ends at or below `top`; the globals and `rt_start`'s locals have 2^32 addresses each from `2^57` up (`ef_begin`). A bound on the bytes in use would not give
  a new object room: the free ones may be in pieces.
- **What a call takes of stack and of MIR's address space is a function of its arguments**: 102 functions of the image call themselves, and their need grows
  with the tree.
- **Refused, and a finding when it happens**: a part of a pointer copied by itself; an address passed as an integer, which is MIR's address there (`rt_sys6`
  takes such); a block whose allocation LLVM removed and that is never freed; two copies of one constant at different offsets in a page.

The MIR semantics must also grow to what these functions use: raw pointers, `Rc`/`Box` graphs, trait objects, drop glue and
the bodies of `core` and `alloc`. Functions of theirs that Verus gives a spec to would then be checked against their MIR, so
this shrinks that trust as well.

### 7.5 Functions that are instructions

`asm_row(img, sym, c)`: from every state that meets `c.pre`, the code at `sym` returns in one that meets `c.post`, and its trace
is a function of its address, `rsp` and the words `c.pubs` names. The proof runs `step::run` on the bytes. `mem` has the
first four. `check_table` accepts nothing unless they pass, because any row may call them.

## 8. Translation validation (`tv`)

As built for `fn_refines` rows. `eff` rows are refused.

- **Terms** (`tv_term`). Both sides are run over one arena of 64-bit terms: variables, constants, bit-vector operations,
  truncation, and loads from the memory at entry. The first 20 variables are the load base, FS base, return address, `rsp`
  and the 16 registers at entry. A valuation gives them values.
- **Normal form.** A term is built by constructors that apply the rewrite rules (`tv_bits`, `tv_term`), each proved to keep
  the value, so equal terms get the same index. There is no SMT solver in the trusted base. A missing rule rejects a
  function; it never accepts one.
- **States** (`tv_sym`). The MIR frame is a function of the valuation (`sframe`). The machine state is a relation (`msim`):
  registers, flags, the stack slots written, the XMM registers known as pairs of terms, and the writes outside the call's stack.
- **Memory** (`tv_mem`). `Rho::mem` is the memory at the last cut, not at entry: a `Load` term reads it, so a segment never has to
  relate two memories, and a cut after a store or a CALL starts from the new one. `MS::log` lists the writes since, as address and value
  terms; off the call's own stack the machine's bytes are `Rho::mem` with them (`mem_now`). `Rg` describes the integers a reference
  parameter points to, by entry registers only, so it holds at every point of the call; one marked `x` is exclusive (a `&mut`, the
  result area): writable, off the stack and the return address, and it meets no other region (`rgs_ok`, `Rho::gs`). Every byte that is
  neither the call's stack nor in an exclusive region is the entry's at every point (`same_off`), which is what keeps the code, the
  image's constants and the return address in place and gives `exit_rel` its frame condition. There are no memory terms. A read (`tv_log`) drops the
  writes shown to lie in other exclusive regions; of the rest the last that covers the bytes gives the value, bytes that none meets are
  `Rho::mem`'s, and a write whose place in the region is not a constant makes the read refused.
- **`&mut` parameters** (`tv_entry_at`, `tv_mir_loc`, `tv_ret`). The pointee's fields are load terms at entry, with a fact for each int whose
  type has less than its bytes allow (`tv_entry_max`: a `bool` is at most 1). MIR writes go through locations, a slot and a path of fields; a reborrow is
  a location too. At the return the bytes of the region must hold the slot's value by its shape, whether written or not.
- **What a return leaves** (`tv_shape`). `Sh` says which bytes make which part of a MIR value. `Ends` gives the result's shape, in
  rax:rdx or in the area behind the hidden pointer, and the shape of each `&mut` slot; `at_ret` promises them (`ends_ok`). `tv_entry` derives
  shapes from layouts and proves that `ends_ok` is the ABI's `repr`; the explorer checks the machine's bytes against the MIR frame.
- **Transfer contract** (`tv_step::transfers`). From every state the symbolic one describes, `step_instr` succeeds, leaks
  exactly the leaks given as terms, and ends in a state the new symbolic one describes. It may use the regions and the path's
  facts. One file per instruction group; `None` refuses and claims nothing.
- **The image's constants** (`tv_rom`). A read-only word of the image is one more entry of the region list, `RLen::Rom`: its offset and value,
  or the load base plus one where a RELATIVE relocation fills it (a GOT slot). `check_fn` picks the words by looking at the code; `rom_x`
  reads each from the image and refuses one that may be written after start-up (RELRO counts as read-only) or that a relocation meets in part;
  `lemma_rom` gives it in every state the image is `loaded` in. A load whose address is the base plus a constant under the path's
  facts is then a constant (`tv_step_ro`), also after writes, and an indirect JMP to such an address is a jump.
- **Case splits** (`tv_case`). A read through a table of the image at an index the facts do not fix is split over the values they
  leave the term under the index (at most 1024; those a fact refutes are dropped). So is, once per path, a byte the facts compare, at a return
  that does not match otherwise. Branches whose condition the facts decide after simplification (`decide`, `tv_lows`) are not split.
- **MIR side** (`tv_mir*`, `tv_mt`). A tree of paths with their events; calls to loop-free bodies are unfolded in place. A path
  on which MIR panics is `Dead`: the machine code there is not looked at.
- **Certificate** (`tv_fun::Cert`): the code length and a list of cuts. A cut (`tv_cut`) is a MIR block of the row's own body, an
  address, the symbolic state of both sides over its own arena, facts, and where each of its own variables is read from when it
  is entered. Cut 0 is the entry, built by the checker (`tv_entry`). Every loop needs a cut.
- **Checker** (`tv_seg`, `tv_mx`). From each cut it runs the MIR first, then the machine at each leaf under that path's facts.
  Both must reach the same cut, or both return with the result in place. It also shows that the row has an entry whose MIR run
  completes (`sat_row`), so that no claim is vacuous.
- **Leakage** (`tv_leak`). The trees, read as a program over the public words and the MIR trace, are the row's `LeakFn`. If a
  leaked term is not a function of those, the row still refines but has no leakage function.
- **Rows by each other** (`tv_run`). A row's head, its `Sig`, is made for all rows before any is checked: instance, address, stack bound, cuts, the
  regions, the result. `claim` says of row `k` at MIR fuel `n`: from every state at its cut 0 (`ent`) whose MIR call completes, the machine returns
  with the result (`at_ret`) and leaks what the trees of the rows say (`leaks_as`). `Cx` gives the explorer the heads, and `rows_ok` the claims
  for all calls of less weight. The run is stated without its end (`gos`: whatever return address and `rsp` above), so a callee's run is a piece of its caller's.
- **MIR runs that stop at a call** (`tv_kont`, `tv_mt`). A MIR path ends at a return, a cut, or a call that is a machine CALL too (`ML::Call`, with the
  callers that wait, `KF`); `todo` says what the MIR run still does from there, `resume` goes on after the callee's return. Weights
  (`pw`, three to the fuel) make a call and what follows it smaller than the run they are part of. A call gives values that no term names:
  the path goes on under a valuation with more variables (`tv_same::same`), and `Rho::cs` keeps the call's events and leaks.
- **The CALL rule** (`tv_step_call`, `tv_callee`, `tv_call`). The CALL is one step: it pushes the return address and goes to an address in the image,
  its own or one the path's facts fix (a GOT slot, `tv_rom`). At the callee's address, if the MIR path has come to a call of the same instance,
  `enter_row` checks that the state is one the callee's row starts from, at a layout of its own (`lay_of`): return address and `rsp` as
  pushed, the callee's stack bound within the caller's, every region the callee reads one of the caller's, arguments and entry facts equal as
  terms. After the return the volatile registers are 16 new variables, rax's low bytes are the MIR result, slots above the callee's stack keep
  their terms, flags and XMM registers are not known. A callee may write its result area and by-value copies: their bytes
  are new variables after the call (`tv_wrote`). So are the pointees of its `&mut` parameters (`tv_back`): the callee's entry slots must equal those the MIR call
  gives, its final ones are read out of the new bytes by the pointee's shape, and `after_call` writes them back as MIR does. The bounds
  of the shapes (a `bool` is 0 or 1) are facts from then on. Refused so far: a tail jump, a system call, and a caller that leaves out
  a store because its callee overwrites the pointee unread (LLVM's `writeonly`): the callee's row holds from equal entry slots only.
- A CALL of `memcpy`, `memmove` or `memset` with a constant length is one step of the machine that no MIR call matches (`tv_memcall`, `calls.md` §3).
- **Table** (`tv.rs`). `row_step`: in every table that begins with the rows so far, row `k`'s claim at fuel `n` follows from all rows' at less;
  `lemma_all` closes the circle by induction on the fuel, and `lemma_refines` turns the claims into `fn_refines`. A row may use the leaks of
  the rows before it only: a call to itself or a later one costs it its leakage function, not its claim.
- **The producer** (`tests/cuts`, on `phase-x86-tvdiv` and not merged here yet) proposes the cuts of loops; nothing it says is trusted. For the rest it is to run LLVM's debug locations, register liveness and search.
- **Pairs.** A 128-bit integer of MIR is `SV::Wide(lo, hi)` (`tv_wide`, `tv_mir_wide`) and an XMM register is `Some((lo, hi))` or unknown
  (`MS::x`, `tv_xmm`): two 64-bit terms each, so there is no 128-bit term and no rule for one. 16 bytes of memory are two words.
- **LLVM's vectorisers are to be off** in the shipped build (`-Cno-vectorize-loops -Cno-vectorize-slp`), and the checker refuses every lane
  narrower than 8 bytes. The decision and the numbers are in §8.3.
- **The gate** runs the checker on the executable that ships and names its hash. It must be complete: every address
  reachable from the entry point lies in an accepted row or a byte routine.

**Accepted so far**, on the bytes of the shipped binary: `wire::varint::varint_len`, `crypto::bignum::ct_mask`,
`crypto::siphash::siphash24_16`, `crypto::mont::load_be64`, the read under every P-256 conversion, `loader::load::big::mask8`,
`h3::message::tchar_lc` (a jump table) and `h3::qpack::huffman_table::huff_sorted` (a 256-entry constant table).

### 8.1 What the checker refuses

- **Every row of the std build.** It imports from glibc, so `elf::loaded` holds of no state and no entry exists
  (`sat_row`, `mem_img::img_ok`). Rows can be accepted once the build has no libc (D8, `cl-x86-rt`). The tests drop those relocations.
- **Census** (`tests/tv_survey.rs`, 2026-12-22, every local's layout in the dump). *Std build*, 1,822 symbols: 14 accepted with all they call, 908 stop
  at the signature, 759 have no MIR body of that name in a dump (std, core, dependencies), 50 need cuts, 53 stop on the MIR side, the rest at a call, the return or an instruction. *Static executable*, 851 symbols, each with
  its MIR instance from `image.txt`: 20 accepted with all they call, 645 stop at the signature, 85 on the MIR side, 49 are loops for which no cuts were
  found, 11 are assembly or have no body, the other 41 stop at a call, the return, an instruction or the witness. LLVM has inlined most small pure functions. By types, through references (`TV_OWNS=1`), 702 of the 840 with
  a body have a `Box`, a `Vec` or another raw pointer in the signature and 84 more in a local only: those need `bytes.md`. 25 of the 651 signatures refused before `&mut` was accepted by shape had none.
  They have a `&mut` (`sha256::compress`, `heap::setup::set_class`; accepted by shape since), arguments past the sixth register (`gcm::ghash_padded`, `rsakey::congruent`) or a
  `&str`; `abi.rs` states stack arguments already, so they are work on the checker alone. Most also loop or call a function without a row.
- **Rows of the shipped file.** `check_table` accepts 12 of the 20 as one table, the test's list on the static executable, with nothing left out of the file
  (`tests/tv_data.rs`, `table_of_the_static_executable`); 7 have a leakage function. The policy must let the translator into every crate of the
  dump (`translate-crate`), as the witness check goes through it; `cpol`, which the semantics reads, does not hold that list.
- **CALL** to a function that has no row, unless only panicking paths reach it; a table read whose index may be one of more than 1024 values.
- **Instructions**, by table (§8.4): IDIV; DIV of one byte, with a divisor that may be 0, or with a high half not known to be 0; SHLD, SHRD, ROL and ROR by CL below 8 bytes; BSF, BSR, TZCNT, LOCK, REP, SSE lanes.
- **MIR**: `/` and `%` of a signed type and of a `u128`, `i128`, writes to an element at an index only bounded. Arguments past the sixth register, and the types §8.5 refuses.
- Very large bodies need stack: the checker recurses along paths (`reset_scan`, 6 KB of code, overflows 2 MB).

### 8.2 What the dump lacks

With `CT_LAYOUTS=all`, `tools/ct-driver/src/dump.rs` writes the layout of every local's type and of all it holds. Still missing:
**rustc's own pass modes** (`FnAbi`: `PassMode` of each argument and of the result), as a cross-check. `abi_pass` derives them from the
psABI's rules, but the Rust ABI is unspecified and the derivation has nothing in the dump to be compared with.

The three trial functions of `tasks.md`:

| Function | Stops at |
|---|---|
| `crypto::bignum::select_n` | a loop: the producer's cuts; CALL to `memset`, `memcpy` |
| `wire::varint::parse_varint` | its result, at the return |
| `crypto::p256::scalar_in_range` | after a CALL of `mont::load_be64` |

### 8.3 LLVM's vectorisers: off

The choice was between a build without them and a checker of their output. Measured on the shipped profile, before the flags:

| | before | `-Cno-vectorize-loops` | both off |
|---|---|---|---|
| lane instructions in our nine crates | 769, of 35 opcodes, in 35 functions | 226 in 24 functions | 0 |
| instructions of our crates | 114,969 | | 113,552 |
| bytes of `os` | 1,556,912 | | 1,546,960 |

| Instructions executed (callgrind), the build of `ct-binary.sh` with the flags as the only difference | vectorised | both off | |
|---|---|---|---|
| a connection with two requests, start-up not counted, two runs | 308,567,905; 314,284,946 | 315,420,442; 315,419,757 | +0.4% to +2.2% |
| AES-GCM seal, 1,200 bytes | 9,818,393 | 10,521,726 | +7.2% |
| AES-GCM open, 1,200 bytes | 9,818,455 | 10,521,851 | +7.2% |
| SHA-256, 1,200 bytes | 87,537 | 90,934 | +3.9% |
| ECDSA signature | 69,459,370 | 69,503,919 | +0.06% |

The executable of the std build goes from 1,557,032 to 1,547,112 bytes, the static one from 587,104 to 574,848.

Nearly all of it is the SLP vectoriser in `crypto::aes::encrypt_rk`. Both are turned off, for these reasons:

- **Least trust.** A checker of lanes relies on the model's meaning of 35 more opcodes, for code we need not have. Without them our crates use
  SSE to copy 16 bytes and to zero them, and nothing else.
- **Maintenance.** A loop taken four at a time needs a cut that relates it to four MIR iterations, with a scalar tail, and reductions
  reordered; which shape comes out changes with each LLVM. The flags are two words.
- **Constant time.** No secret passes through a shuffle or a horizontal mask.

What is left: the precompiled `core`, `alloc` and `std` keep their lanes (545 instructions) until `rt` builds them from source with the same
flags. **The flags are set**, in every flag list of `.cargo/shipped.toml` (the profile's and each package's; `shipped_check` in `scripts/ct-lib.sh`
requires them). They change the object code of `crypto`, and `scripts/ct-binary.sh` asks for each changed symbol to be read again (`docs/crypto-binary-audit.md`, `docs/crypto-binary-digests.txt`, `tools/ct-binary-shape.txt`), with the pinned
binutils 2.47; `landing.md` §6 lists them. `scripts/ct-check.sh` gives the verdicts it gave before.

### 8.4 What each step file accepts

A memory operand, read or written, is the stack frame or a region (`tv_step_src`, `tv_step_dst`), if not said otherwise. A form not listed is refused.
Flags not listed become unknown, and an instruction that reads an unknown one is refused.

| File | Forms | Flags known after |
|---|---|---|
| `tv_step_adc` | ADC, SBB at 1, 2, 4, 8 bytes, CF known | all |
| `tv_step_rmw` | ADD, SUB, AND, OR, XOR, NOT, NEG, INC, DEC, SETcc whose destination is in an exclusive region | as on the stack |
| `tv_step_sh` | SHL, SHR, SAR by a constant, 1 or CL; SAR of 1 or 2 bytes only by a constant below the width | ZF, SF for a constant count other than 0 |
| `tv_step_rot` | ROL, ROR by a constant below the width | ZF, SF stay |
| `tv_step_div` | DIV at 2, 4, 8 bytes, the high half (`rdx`) the constant 0, the divisor not 0 by the facts: its range, an odd value, or a branch's fact on it. Results `x / y`, `x % y` | none; `Vt` is `rax`, `rdx`, the divisor |
| `tv_div_term` | The terms of `/` and `%` for both sides, and at 4 bytes `Low(4, x)` for `x` when the facts put `x` below 2^32 (LLVM's branch on `(x \| y) >> 32`) | |
| `tv_rule_div` | Rules of `Div(x, c)`, `c` no power of two: `Mulh(x, m) >> s`, `x * m >> k` that cannot wrap, `(((x - q) >> 1) + q) >> s`, a shift or quotient of either, a quotient masked by `-2^k`. `magic` checks the bound for every `x` the shape allows | |
| `tv_rule_lin` | `c * z ± d * z`, `x + (-c) * z`, 0 shifted, a mask of a truncation that keeps the mask's bits | |
| `tv_step_shcl` | SHLD, SHRD, ROL, ROR at 8 bytes by CL, any count (mod 64); `rol -2, cl` is `!(1 << cl)` | double shift: none; rotate: ZF, SF stay; `Vt` is CL |
| `tv_dshv`, `tv_select` | The double shift by a count not known, right at 0 too; `if t { v } else { o }` as one term for CMOVE and CMOVNE | |
| `tv_mir_div` | MIR: `/` and `%` of unsigned integers to 64 bits by a constant or a variable; event `DivOps`. A divisor of 0 has no value in MIR | |
| `tv_wide_sh` | MIR: `u128` `<<`, `>>` by a word not known, mod 128; event `Shamt` | |
| `tv_wide_mul` | MIR: the overflow flag of a `u128` `*`, any operands, in LLVM's shape | |
| `tv_step_mul` | MUL at 4, 8 bytes | CF, OF |
| `tv_step_shd` | SHLD, SHRD at 8 bytes by 1 to 63 | none |
| `tv_step_bt` | BT, BTS of a register at 4, 8 bytes, the bit a register or an immediate | CF; ZF stays |
| `tv_step_bsw` | BSWAP at 4, 8 bytes | all stay |
| `tv_step_sse` | MOVAPS, MOVDQA, MOVUPS, MOVDQU; PXOR, XORPS, PAND, POR; MOVD, MOVQ with a general register or memory | all stay |

- A 16-byte load may also come from the image's constants (`tv_rom`, two words). MOVAPS and MOVDQA need an address that is a multiple of 16:
  accepted when the offset in the image is one and the image is linked for fixed addresses, whose load base `elf::loaded` puts at 0 (`RLen::Rom`'s `al`).
- An aligned SSE access is accepted at `rsp + c` for a constant `c` with `c % 16 == 8`, `rsp` the one at entry (the psABI's alignment,
  `mem_rel`); at any other address it is refused, since the access would fault if it were not aligned.
- MIR's `u128`: `+ - * & | ^`, comparisons, checked `+` and `-`, `!`, casts, shifts by a constant or a word, constants, checked `*`.
- **Rewrites.** Each file states the equation it uses and proves it for all values; a rule that does not match leaves the term as it is.

| File | What it makes one term |
|---|---|
| `tv_rule_or`, `tv_rule_low`, `tv_rule_part` | an OR of disjoint parts and their sum; a truncated chain and the chain of the truncations; bytes cut out of a wider load and the load of those bytes |
| `tv_rule_msk`, `tv_rule_bool`, `tv_rule_brw` | the masks of constant-time code, from a bit of a byte, from a `bool`, from a borrow |
| `tv_rule_eq`, `tv_zbit`, `tv_facts` | `x - y == 0` and `x == y`; `x & 1` of a `bool`; what a fact says of the parts of its term |
| `tv_canon`, `tv_lin`, `tv_carry` | any order and grouping of a chain; comparisons of sums modulo 2^64; the carries of a column added in any order. Tried only where two terms still differ |
| `tv_ord` | a comparison that the path's facts decide, by a search of bounded depth |

- MIR calls of `slice_subrange` and of `declassify` keys are events of their own (`tv_mir_leaf`).
- The carry of `x + y` is `sum < x` whichever operand it is compared with (`tv_rule_carry`), and chains of ADD and of XOR have one order
  (`r_chain`), so LLVM's choice of operand does not show.

### 8.5 Data by shape

For `fn_refines` rows, parameters and results that are tuples, structs and enums, references to them, copies the caller made, and the result area.

- **Layouts** come from rustc, in the dump (`CT_LAYOUTS=all`: every local's type and all it holds). Nothing is trusted beyond the dump: a wrong
  layout is a wrong statement of the row, as a wrong MIR body is. A type without a layout row is refused.
- **A shape** (`tv_layout::Sh`) is a type with its layout read off: ints, `()`, parts at offsets, variants by tag. `x_shape` is *right*: what
  the shape accepts, `abi_val::repr` accepts. That is what a result needs. What it does not know is `No`, which accepts nothing.
- **An exact shape** (`tv_exact`) has the other direction too: every representation is one it describes. That is what a parameter needs, whose
  bytes must determine its value. `x_exact` checks it against type and layout again.
- **Parameters** (`tv_par`, `tv_entry_at`). In registers, or as a region: what a `&T` or `&mut T` points to, or the caller's copy of a by-value argument. The
  last two are the callee's to write, at offsets the checker knows; at the return a `&mut`'s bytes hold its slot's final value. An enum becomes a choice on its tag (`SV::Sel`); `tv_fork` settles it
  by the path's facts and runs a block that reads an unsettled discriminant once for each side, within the tree's work budget.
- **Results** (`tv_ret`). In rax and rdx, or in the area behind the hidden pointer, whose address must be in rax at the return. The bytes are
  compared along the shape of the MIR value: the tag's, then the active variant's fields. Padding and inactive bytes are not looked at.
- **Results of calls** (`tv_res`). `()`, an aggregate in rax and rdx as fresh terms read by the callee's shape, or what the callee stored in the area
  the caller gave it on its own stack (`tv_area`, `tv_wrote`).
- **Refused**: `Box`, `Vec`, raw pointers, a store at an index only bounded, references inside aggregates, unions, niches
  whose tag values do not tell the variants apart. `ctcore::sem::Val` has no heap, so the first three can have no `fn_refines` row: they need
  rows on `sem_eff` (`bytes.md`).

Two functions of the std build are refused because their machine code does not keep the row's statement, not for want of a rule:

- `crypto::ecdsa::reduce_n` is internal to its crate and LLVM changed how it takes its arguments, so nothing holds at a psABI entry.
- `loader::load::der::tlv` returns through the hidden area without leaving its address in rax, as its callers do not read rax.

`tests/tv_data.rs` checks shipped functions of each kind with every bit of their code changed; each change that passes is listed with why it means the same.

## 9. Translation validation or verified compilation

| | Translation validation (recommended) | Verified compilation |
|---|---|---|
| To build | checker with proof, producer, rewrite rules | MIR-to-x86 compiler with proof, assembler, linker |
| Shipped code | LLVM's, as fast as today or slightly slower | a simple compiler's, several times slower to be expected |
| alloc, core | their machine code is checked as it is | must be compiled too |
| Toolchain update | may reject functions that passed; re-tune | no effect on the backend |
| Main risk | functions that LLVM transforms beyond the rules | speed, and the size of the compiler proof |
| Partial result | useful per function: crypto first | useful per function if both compilers' code can be linked |
| Remaining trust | the model and the checker's own binary | the model and the compiler's own binary |

- **Speed decides against the compiler.** A P-256 signature already takes about 15 ms. Making handshakes several times
  dearer lowers the cost of a denial-of-service attack.
- **It has been done at this scale.** Sewell, Myreen and Klein validated gcc's output for seL4, 9,500 lines of C, fully at
  `-O1` and for most functions at `-O2`. Our binary is larger, and their method used SMT solvers.
- **Fallback.** A function that resists can be rewritten in simpler Rust, or have an instruction-level body proved
  directly against the model. That is verified compilation by hand for that function, with the same statement.

**Cost.** The basis is measured: phase ctasm took two weeks (2026-12-09 to 12-22) and 54,576 lines for constant time
only, with 7,393 of them for its AST, decoder, semantics and ELF reader; 18 of its roots are still rejected. `ctmir` is
41,472 lines. The figures below are estimates from that, not measurements.

| Part | Lines, estimated | Parallel sessions |
|---|---|---|
| model: groups, ELF, ABI, system calls | 9,000-12,000, of which about 6,000 move from ctasm | up to 9 |
| checker, soundness, rewrite rules | 40,000-70,000 | 3-5 after its internal interface is frozen |
| MIR semantics of the whole program | 20,000-40,000 | 2-4 |
| producer (unverified) | 5,000-10,000 | 1-2 |
| byte routines and their proofs | 1,500-3,000 | 1 |
| start-up, system calls, allocator without std | 3,000-6,000 | 1-2 |
| verified compiler instead of checker and producer | 60,000-100,000, plus the same MIR semantics | |

**Order and stop points.** (1) The model and its differential test, which already replaces P-CPU's wording by a precise
one. (2) The non-allocating crypto roots. (3) `wire`, `byteq` and the parsers. (4) The rest of the server, on the image without libc.
(5) `main`. Before (3), decide on the evidence of (2) whether the acceptance rate justifies going on.

## 10. The binary measured

The figures are those of `docs/x86/inventory.md` (merged here from `phase-cl-x86-inventory`, 0a7e2db5), whose build is the shipped
one under `ct-driver`. This crate was written from a separate `objdump` count at e25b2f2c; the two agree on the total
(202,035 instructions, leaving out 13,867 of `int3` padding) and on the mnemonics.

- **Our nine verified crates**: 626 functions, 105,876 instructions. **std**: 28,833 compiled in our build and 65,396
  precompiled with the toolchain. The precompiled part's MIR is not in our dump; D8 removes most of it and builds the
  rest from source.
- **The verified crates use a small subset**: no LOCK, no REP strings, no bit scans, no FS access, seven DIV (all in
  `quic`). Groups `str` and `atomic` and the scans exist only for precompiled std, and may go with it.
- **Indirect branches in the verified crates**: 4,871 through a GOT slot, 485 through a register that only fixed addresses
  reach, 40 jump tables, none with a computed target. The checker needs those three patterns and no general points-to
  analysis there. std has 146 with a computed target (trait objects, function pointers).
- **GOT slots are constants of `loaded`**: BIND_NOW fills them before `_start`, and they lie in the RELRO segment.
- SSE and SSE2 only, no float arithmetic, no `syscall` (D8 adds it), no fence, no `cpuid`.
- `bcmp`, `memcpy`, `memmove`, `memset` and `strlen` are IFUNCs in glibc: the loader picks their code by CPU, and glibc
  holds AVX and AVX-512 code. No fixed code could have been proved, which is a further reason for D7.
- The crates that print backtraces (gimli, addr2line, rustc_demangle, miniz_oxide) are about 19,000 instructions. They go
  with std (D8).
- **The same source built with `-Zbuild-std` and `compiler-builtins-mem`** (ctasm's `shipped.toml`, std still in, measured
  2026-12-22 on this branch): 162,600 instructions outside padding. New forms: STD, CLD and REP STOS, all in `memmove` and
  `memset`. The four byte routines and `strlen` are no longer imported. The dispatch of `decode::fam` has a group for
  every opcode in it but `hlt`. That is a check by a script over opcodes, not of whole operand forms.
- `_Unwind_Resume` has 1,144 call sites, all on panic paths. `panic = "abort"` removes them and their landing pads (D8).

## 11. Relation to phase ctasm

`origin/phase-sc-ctasm` (18ce0032, unmerged) proves constant time of the crypto roots directly on the linked ELF, one side
only: it needs no MIR and says nothing of results. The two phases complement each other.

- **D6, one CPU model.** `crates/x86` owns it. Two transcriptions of the SDM would be two things to trust. When ctasm
  merges, its `isa`, `sem_*`, `decode_*`, `elf` and `doit` are replaced by this crate's. `docs/x86/tasks.md` maps the files.
- ctasm's theorem is the quicker route to constant time for the roots it accepts. `theorem_carry_ct` is the route for the
  rest, and the only one that speaks of behaviour.
- **Errors found here that ctasm shares** at 18ce0032: `sem_data::xv` gives only the low 8 bytes of a 16-byte memory source, so
  a form off Intel's list (`xorpd xmm, m128` in crypto) hides the upper half; its REP MOVS leaks only the count, though REP
  MOVSQ is off the list; `doit` keeps shifts by CL and REP STOS as constant time; and DF is assumed clear.
- **Differences to resolve in the move**: ctasm's decoder is a relation with `choose`, ours is a function (D3); DF, LOCK, FS,
  scans, sign-extension forms and 13 SSE forms are new here.

## 12. What stays trusted, and which rows close

| Trusted after the phase | Why |
|---|---|
| The model as the CPU's specification (P-CPU, reworded) | `isa`, `state`, `prim`, `decode`, `grp_*`, `step`, and `leak` with its reading of Intel's list. Tested against the CPU, not proved |
| Microarchitecture below the leakage model | speculation, frequency scaling, contention (as today) |
| `elf_image`, `loaded`, `mem`'s contracts and the ABI relations as statements | part of what the claim means |
| The system call contracts (`sys`) | P-OS, read at the SYSCALL instruction (D8). No libc, dynamic loader or unwinder |
| The constant-time mode DOITM, after start-up's check, and on hosts that have none | P-CPU's condition, by the owner's ruling (D9) |
| The MIR channel, `ctmir::sem` | the claim meets the source proofs at MIR |
| **The checker's own executable** | rustc and LLVM compile it, as they do Verus and Z3 |

The last row needs care: the toolchain leaves the trusted base for the *server*, not for the tool that checks it. A
compiler bug would now have to hit the checker so that it accepts exactly the function another bug broke. Building the
checker twice, at different optimisation levels, and demanding equal answers reduces this further.

| `TRUSTED.md` item | Effect when the phase lands |
|---|---|
| Row "Compiler and CPU preserve MIR-level CT" | closes for the compiler; its CPU part moves to P-CPU |
| P-CPU | reworded: "the CPU behaves, and leaks, as `x86::step` says; the kernel enabled DOITM, or the CPU does not enumerate it" |
| The three "Timing of ..." rows | their compiler caveat goes; the rest of each row stays |
| P-OS 2, "sufficient stack" | becomes a checked bound against a stated stack size |
| P-OS 2, "maps the binary as built" | stays, for the kernel alone: no dynamic loader takes part |
| P-OS 3, the allocator's contract | closes: our allocator is checked code over `mmap`'s contract |
| P-OS 5, the forwarding | reworded per system call at the instruction; std's and glibc's wrappers are gone |
| The unverified adapter `crates/os` | its system-call part gets rows; what remains is `main`'s glue |
| `docs/crypto-binary-audit.md`'s digest gate and manual read | superseded for each function with an accepted row |
| P-MIR, the MIR channel, the RFC specs, the cost model | unchanged |

No row changes until the checker accepts the functions the row names. This branch does not edit `TRUSTED.md`.

## 13. Prior art

| Work | What it does | What we take, and what differs |
|---|---|---|
| Sail (Armstrong et al., POPL 2019, 10.1145/3290384) and [Islaris](https://www.cl.cam.ac.uk/~jp622/islaris.pdf) (PLDI 2022) | authoritative ISA semantics for Armv8-A and RISC-V; Islaris simplifies them per opcode with an SMT solver and proves programs in Iris | Arm publishes a machine-readable ISA; Intel does not, so ours is a transcription. There is no Verus back end for Sail |
| [Dasgupta et al.](https://fsl.cs.illinois.edu/publications/dasgupta-park-kasampalis-adve-rosu-2019-pldi.pdf) (PLDI 2019) | executable K semantics of user-level x86-64, 774 mnemonics, tested against hardware; found errors in Intel's manual | the case for our differential test. We need 141 mnemonic forms |
| RockSalt (Morrisett et al., PLDI 2012, 10.1145/2254064.2254111) | Coq model of a 32-bit x86 subset with a decoder derived from grammars | decoder correctness as its own concern. Our decoder is a function by opcode group |
| CompCert (Leroy, CACM 2009, 10.1145/1538788.1538814), [CompCert-CT](https://eprint.iacr.org/2019/926) (POPL 2020) | verified C compiler to assembly; the CT version proves that compilation preserves constant time | the verified-compilation alternative (§9). CompCert's theorem ends at assembly text, with the assembler and linker outside it; ours starts at the linked file |
| [Jasmin](https://eprint.iacr.org/2021/650) (structured leakage, CCS 2021) | verified compiler for a crypto language; each pass has a leakage transformer | our `LeakFn` is such a transformer, found per function instead of per pass |
| Vale ([2017](https://www.usenix.org/conference/usenixsecurity17/technical-sessions/presentation/bond), [POPL 2019](https://www.andrew.cmu.edu/user/bparno/papers/vale-popl.pdf)) | hand-written assembly proved against an x64 model in Dafny, then F\*, with a proved taint analysis | same trust shape: ISA model, prover, SMT. The fallback in §9 is Vale's method |
| [Serval](https://6826.csail.mit.edu/2020/papers/serval.pdf) (SOSP 2019) | symbolic evaluation of ISA interpreters in Rosette, for finite systems code | an interpreter as the spec. Unbounded loops are outside it, ours need cuts |
| Necula (PLDI 2000, 10.1145/349299.349314), Tristan and Leroy (POPL 2008, 10.1145/1328438.1328444) | validation of gcc passes; validators with a machine-checked soundness proof | the second is our architecture: untrusted transformation, proved validator |
| [Sewell, Myreen, Klein](https://www.cl.cam.ac.uk/~mom22/pldi13.pdf) (PLDI 2013) | refinement of the seL4 binary from its C semantics | closest in goal and scale. Theirs trusts SMT solvers; our checker is one proved program |
| [arm-tv](https://www2.cs.utah.edu/~regehr/papers/arm-tv.pdf) (OOPSLA 2025, 10.1145/3763147) | validates LLVM's AArch64 back end by lifting to LLVM IR and asking Alive2; found over 40 miscompilation bugs | evidence that the trust we remove matters. Bounded loops, and a trusted solver |

## 14. References

- Intel 64 and IA-32 Architectures Software Developer's Manual, Vol. 1 (state, flags, addressing), Vol. 2 (formats,
  instruction pages, Appendix A opcode maps), Vol. 3A (locked operations). Section numbers move between editions; code
  comments name the section and, for instructions, the page heading.
- Intel, "Data Operand Independent Timing Instructions", document 768547.
- System V Application Binary Interface, AMD64 Architecture Processor Supplement (psABI), and the ELF gABI.
