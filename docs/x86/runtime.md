# The static executable: runtime, allocator, start-up

Tasks `cl-x86-rt` and `cl-x86-doit`; the design is `docs/x86/design.md` D7 to D9. The std build is still the shipped one.
This executable is built beside it and holds the same server.

```sh
scripts/static-build.sh                          # target/static/x86_64-unknown-linux-gnu/release/os; fails on any import
X86_STATIC=$PWD/target/static/x86_64-unknown-linux-gnu/release/os cargo test --release -p x86 --test image
scripts/static-interop.sh target/static/x86_64-unknown-linux-gnu/release/os target/release/os   # needs aioquic
```

| What | Where | Status |
|---|---|---|
| Byte routines | `crates/x86/src/mem*.rs`, bytes in `crates/rt/src/mem.s` | proved on `step::run` |
| Allocator, model | `crates/heap/src/model.rs` | proved |
| Allocator, entry points | `x86::alloc`, bytes in `crates/rt/src/rt.s` | proved on `step::run`, refines the model |
| System-call wrappers | `x86::rt_sys` | proved on `step::run` |
| `_start`, relocation, RELRO, constant-time mode | `x86::rt_boot`, `x86::rt_boot_x`, bytes in `start.s` | proved on `step::run` |
| `rt::start`, `rt::alloc::init`, `GlobalAlloc`, panic handler, `os::raw_io` | `crates/rt`, `crates/os` | Rust, tested; it is code that `tv` has to accept |
| The four checks on the built file | `crates/x86/tests/image.rs` | run by `scripts/verify.sh` |

**The assembly files are not trusted.** `check_mem`, `check_alloc`, `check_sys` and `check_boot` read the linked file and compare
its bytes with the ones the proofs ran. The addresses come from the symbol table; a wrong one makes a check fail.

## 1. The build

- `.cargo/static.toml` adds `-nostartfiles -nostdlib -static-pie`, `panic = "abort"` and `-Zbuild-std=core,alloc` to the shipped
  flags. The linker script fragment `crates/rt` passes defines the ends of the relocation table and of RELRO.
- **The verified crates keep their source.** They name `std::..` paths that `core` and `alloc` also have. Feature `nostd` links
  `crates/nostd`, which re-exports those, under the name `std`. Feature `std` is the default, and the proofs run on it.
- `crates/os` has its input and output twice: `std_io.rs` and `raw_io.rs`. The rest of it is shared.
- The executable is position-independent. Its only relocations are `R_X86_64_RELATIVE`.

## 2. The allocator

**Shape.** A request goes to class `b`, the highest set bit of `(size-1) | (align-1) | 15`, whose blocks have `2^(b+1)` bytes.
Each class has its own area and its own stack of free blocks. An allocation pops the stack, or else takes the next block of the area.

| Question | Choice | Why |
|---|---|---|
| Cost per call | at most 25 instructions, proved (`alloc::prompt`), whatever the heap holds | the task asks for O(1) with nothing amortized |
| Splitting and joining blocks | none | joining needs a search or marks inside blocks; a class is never short because of another |
| Bookkeeping | 64 records of 64 bytes and the free stacks, all outside the blocks | the answers cannot depend on what a block holds, freed ones included, and a stray write to a freed block cannot corrupt the lists |
| Order of reuse | last freed, first reused | cache-warm, and a function of the requests alone |
| Waste | under half of a block above 16 bytes, the least size, and freed blocks stay resident | the price of the two rows above |

**The contract** (`alloc_contract`, a `Contract` as `mem`'s, for `tv`):

- *Before*: `heap_ok`, a request of at least one byte, for a free a live block of the same class, and the stack slot outside the records.
- *After*: `heap_ok` again. The heap took `heap::model::step`. Only the allocator's own bytes changed. `served`: the block is live, long
  enough, aligned, and meets no block that was live before; the null answer comes only when the class has no block left.
- **The address is a function of the requests**: `answer(h0, rs, r)` over the heap `h0` at start-up and the requests `rs` since.
  Nothing a block holds enters it.
- *Trace*: `alloc_leak`, a function of the arguments and of the class's record, which are themselves functions of the requests.

**Memory is reserved once**, one `mmap` per class at start-up; no call to the allocator enters the kernel.

- Each area is 2^36 bytes, or the largest smaller power of two, down to 2^22, that the kernel grants. Start-up exits with a message if
  a class of blocks up to 64 KiB gets less. A larger class may stay empty, and then its requests fail.
- This is address space. A page costs memory from its first use on.
- `sys_post`'s `mmap` row allows no `MAP_NORESERVE`. So the kernel's overcommit heuristic, strict mode (`vm.overcommit_memory` = 2)
  or `RLIMIT_AS` may refuse the first sizes. That is what the halving is for; `cl-x86-sys` could add the flag.
- With transparent huge pages set to `always`, the first touch of an area may cost 2 MiB.
- `realloc` keeps the pointer while the class stays the same. Else it allocates, copies and frees.

## 3. System calls

- `rt_sys6(nr, a0..a5)` moves its arguments to the kernel's registers, makes one SYSCALL and returns rax. Its row says so, with
  the state before and after the call, so `sys_post` can be applied to it. Its trace is that of the call.
- `rt_exit` calls `exit_group`. **A UD2 follows its SYSCALL**: `sys_post` of `exit_group` says nothing of the state it leaves, so
  a run would go on into whatever bytes come next. `check_sys` compares the UD2 with the rest, and `exit_ok` says that every
  run entered there ends `Faulted` after exactly that one call.
- SYSCALL occurs three times in the executable: in `rt_sys6`, in `rt_exit` and in `_start`. `tests/image.rs` searches every byte
  offset of the code for others.

## 4. Start-up

`_start` relocates the image (`rt_reloc`), protects RELRO with mprotect, asks for the constant-time mode, reads it back and calls
`rt_start(stack, mode)`. The return address is that of a UD2.

**`boot_ok`**, what `check_boot` establishes, for every load address, every state the kernel can hand over (`handed`) and every kernel
answer (`env_ok`):

- The run makes one system call, mprotect. If it fails, the run ends in a UD2, before any other code.
- Else it reaches `rt_start` in a state that is `elf::loaded`, which is the premise of every row. rdi is the kernel's stack
  pointer. rsi is 1 exactly if the mode reads as on. Memory outside the image and one stack slot is as the kernel left it.
- A state that satisfies `handed` exists, so the statement is not empty.

**`handed` is what the kernel is trusted for** (P-OS item 2, "maps the binary as built"): the file's bytes at a page-aligned base below 2^56,
each page with its segment's permissions, DF clear, and 8 bytes of stack below rsp apart from the image.

**`check_boot` reads from the file** what the assembly takes from the linker script: that the table `rt_reloc` walks holds exactly the relocations
of the section headers, in order, inside a segment that is not writable; that every relocation lies in a writable segment; and that the
pages protected cover RELRO and no other data.

**Finding: the kernel's table needed a row for mprotect.** `loaded` wants RELRO not writable, and only the kernel can do that. `sys.rs` has
`SYS_MPROTECT` (10) in one shape: a page-aligned range, `PROT_READ`, all of it writable before. Success takes the range out of `wr` and changes
nothing else (mprotect(2)). It is part of the boundary P-OS describes, and `TRUSTED.md` was not edited.

## 5. The constant-time mode

- `isa` has `Setdoitm` and `Rddoitm`, decoded from F3 0F 1E FC and F3 0F 1E F0 to F7 (Intel document 370550-001, §7.1 and §7.2).
- `MState::doitm` is `Nop`, `Off` or `On`. `Nop` is a CPU or kernel without the control: both instructions then do nothing, and
  RDDOITM leaves its register.
- **What start-up proves**: the register is zeroed before RDDOITM, so 1 is read only in the state `On`.
- **For the rest of the run** this rests on two rows of the model: no other decoded instruction changes the mode (WRDOITM is
  refused), and `sys_ret` keeps it across a system call. The second is a promise of the kernel, which has to save the mode with the
  thread (370550-001 §3.1.9). It goes with P-CPU's condition when `cl-x86-land` edits `TRUSTED.md`.
- Where 0 is read, the server says that P-CPU's condition covers the mode, and goes on (D9).
- **Not observed as on**: no machine at hand has the control. The test of the two forms skips the mode and says so.

## 6. Awaiting the owner

Two rows of the model promise something of the kernel that no premise in `TRUSTED.md` names. Nothing that rests on them lands before
the owner decides. Each has an alternative that needs no such promise.

**1. mprotect takes write access away** (`sys.rs`, `SYS_MPROTECT`, `mprotect_ok`).

- *Promise*: after a successful mprotect with `PROT_READ`, exactly the bytes of those pages are no longer writable, and no byte changed.
- *Used for*: `loaded` says RELRO is not writable, and `_start` can only bring that about by asking the kernel.
- *Alternative*: a static image that is not position-independent. The linker fills in every address, so there is no relocation table and
  no RELRO, and constants that hold addresses go to a read-only segment. The kernel then only maps segments with their
  permissions, which `handed` already assumes. `rt_reloc`, its proof and the mprotect row go away.
- *Cost*: the image is at the same address in every run, so address randomization no longer covers its code and static data (it still
  covers the stack and the allocator's areas). The build flags change, `handed` is restated for one base, and `_start` is proved
  again. Not built or tried yet.

**2. A system call keeps the constant-time mode** (`sys.rs`, `sys_ret`, the clause `s2.doitm == s.doitm`).

- *Promise*: DOITM is as it was when a system call returns (Intel 370550-001 §3.1.9: the kernel switches it with the thread).
- *Used for*: `_start` reads the mode back once; the clause carries that reading through the rest of the run.
- *Alternative*: drop the clause, and have `rt_sys6` read the mode back after every SYSCALL, setting it again or stopping when it is off.
- *Cost*: a few instructions per system call, new bytes and a new proof for `rt_sys6`, and a rule for a CPU without the control, where
  the reading is never 1.
- *What it still leaves*: the scheduler. The kernel can switch the thread out at any instruction, by an interrupt or a page fault, and
  no reading shows a mode lost there until the next one. The model has no such switch, so it assumes without saying so that the
  mode survives them. Reading back narrows the promise to the code between two system calls; it does not remove it.

## 7. What stays open

- The Rust side of the runtime (`rt::start`, `rt::alloc`, `os::raw_io`) has no rows until `tv` accepts it.
  `alloc_wit::lemma_setup` is ready for the first of them: the records that `heap::setup` writes give `heap_ok` and an empty heap.
- Making this build the default is the coordinator's decision. `scripts/ct-binary.sh` reads the std build until then.
- **`docs/crypto-binary-digests.txt` has to be written again.** The features `std` and `nostd` of §1 moved crypto's crate hash, which
  the mangled names in the digested text contain. Built with one objdump (2.42), crypto at b8436aea and with the features has the
  same 222 functions, equal modulo the crate hash and the `anon` hashes, and the same shape file; 28 digests move. The tracked file
  was written with objdump 2.47, so `scripts/ct-binary.sh --update` has to run where that is installed.
