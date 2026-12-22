# MIR semantics of the whole program (`ctmir::sem_eff`)

Task `cl-x86-mir`. `ctmir::sem` runs the constant-time subset on value trees, without memory. This semantics runs every function
`main` reaches: raw pointers, heap graphs, trait objects, drop glue, the bodies of `core` and `alloc`, system calls. It is the MIR side
of `x86::eff`. `sem` and its theorems are unchanged.

| File (`crates/ctmir/src`) | Content | Trusted |
|---|---|---|
| `sem_eff.rs` | outcomes, bytes, memory, environment, configurations | yes |
| `sem_eff_ty.rs` | sizes, offsets, tags, which bytes are a value of a type (`norm`) | yes |
| `sem_eff_ev.rs` | constants, places, operands, rvalues | yes |
| `sem_eff_leaf.rs`, `sem_eff_sys.rs` | intrinsics, the allocator, system calls | yes |
| `sem_eff_run.rs` | statements, calls, the step relation, `eff_run`, `prog_run` | yes |
| `sem_eff_val.rs` | the same at `sem`'s values, for `x86::eff` | yes |
| `sem_eff_agree*.rs` | the relation to `sem`, the statement of agreement and its proof | the statement |
| `sem_eff_ok.rs` | the subset: which bodies have a meaning for every construct (`fn_ok`, `closed`) | no |
| `sem_eff_okp.rs`, `sem_eff_okr.rs`, `sem_eff_oks.rs` | proof that no run of a closed set ends in `Unsup` (`thm_prog_ok`) | no |
| `sem_eff_okx.rs` | the checker of the subset, with reasons, verified against `sem_eff_ok` | no |

## 1. Choices

- **Memory is bytes**, as in MiniRust: a sequence of objects (the dump's allocations first, then locals and heap blocks). An index is an
  object's identity and is never reused. A byte is uninitialised or a `u8` with the provenance it was stored with. The value trees of `sem`
  cannot say what a raw pointer reads, a transmute gives or a union holds, and the machine has bytes.
- **Undefined behaviour is an outcome**, `Er::Ub(kind)`. It is not a panic (`Er::Panic`), nor a construct without semantics (`Er::Unsup`),
  nor an environment that breaks its contract (`Er::Env`). No access, cast or operation returns a made-up value.
- **Layouts come from the dump only.** A type without a row is `Unsup`. `CT_LAYOUTS=all` makes the driver write a row for every local.
- **An ill-typed statement is `Unsup`**: the type of an assigned value is the type of its place, and a projected field has the type the
  projection names, by type id. The dump of the whole server meets this at every one of its assignments, projections, arguments and
  returns, so nothing is lost, and the proofs need no separate typing hypothesis.
- **Every free choice is a parameter** (`EEnv`): the kernel's answers and the addresses of heap blocks, locals, globals and functions.
- **One step is one basic block** and the stack of frames is explicit, so a run that never returns is a sequence of configurations.
- **`CallPolicy` has no part**: `sem` lets a policy or a std row stand for a body; here the body runs. Less is trusted.
- Leaves are only what has no body: the compiler's intrinsics, the allocator's four symbols and one wrapper of SYSCALL
  (`os::sys::syscall6`: the number and six arguments, all `usize`, to the value of rax). libc's functions are not leaves.
- `Move` is `Copy`: the bytes stay. The program has one thread, so an atomic operation is the plain one.
- A panic ends the run: the shipped build aborts on one. Calls that panic are recognised by path (`panics`) and only where the call
  has no return target.

## 2. Validity

A typed read or write goes through `norm`: the bytes must hold a value of the type, padding becomes uninitialised, integers lose
provenance. A `bool`, a `char`, a tag, a `NonZero` range, a null or misaligned reference are checked. A reference is also checked for live
memory of its pointee's size when it is made.

Not modelled: Rust's aliasing rules (Stacked or Tree Borrows). A program that breaks only those is given its plain meaning in memory.
`EEnv::strict` adds a simple form of them: reads through a shared reference of bytes written since, writes through one, `&mut`
arguments that overlap, a pointer into an enum's payload after the enum changed variant. It is a device of the agreement theorem, and
`eff_run`'s claims are made without it.

## 3. System calls

`sem_eff_sys` restates the rows of `x86::sys` at the program's memory. The kernel gets addresses and ignores provenance. A failed
precondition is `Ub(Sys)`. An answer the row forbids is `Env`. The part of a buffer past what was delivered becomes uninitialised, since
`sys_post` lets the kernel change it.

## 4. What the driver adds under `CT_LAYOUTS=all`

- a layout row for the type of each local and each constant, for each type argument of an intrinsic, and for what these hold: fields,
  captures, elements, pointees;
- a `calls` row for the type of each function or closure that a body turns into a fn pointer, with the instance it becomes. A type that is
  also called keeps the row of its call;
- a `VTable` row for each (type, trait object type) that a body unsizes or a constant points to, both as type ids, followed by the
  vtable's memory;
- a static's initial value as `Memory`. A thread-local or foreign static stays `Static`;
- a row in `insts` for each function an allocation points to;
- the body of a tuple struct's or variant's constructor that is used as a function.

The dumps that `ct-check` reads are made without it and do not change.

## 5. Agreement with `sem`

`sem_eff_agree::agrees`: for a body of `sem`'s subset, any arguments, any environment and `strict`, if `mir_run` completes then `eff_run`
in some number of steps returns the same result and leaves the same `&mut` pointees, or is undefined, or stops on an unusable
address or an `Unsup` construct. It is not a panic and not a run without end.

- Calls that `sem` answers from its std table or policy are outside (`plain`): there `sem` has an axiom and this semantics runs the body.
- The hypotheses on the dump (`lay_ok`, `const_mem`) are decidable from its tables.
- `sem`'s `Panic` covers undefined behaviour, a panic and a value of the wrong shape, so it claims nothing.

## 6. The twin and the differential test

`sem_eff_x*` are executable twins of the semantics, function by function; `sem_eff_xr::x_prog_run` is `prog_run`. An answer other than
`XOut::Gave` is proved to be the semantics' own, up to the list of system calls made before an `Er`. The environment is concrete: a bump
allocator, and a script of the kernel's answers. `Gave` means a number past the twin's machine types (an address past 2^64, an object past
2^32 bytes, a niche in a 16-byte tag), or a path given to `openat` that is not one object's bytes.

`scripts/eff-check.sh` runs `tools/ct-fixtures/eff` natively and through the twin, with and without `strict`:

- `good` and `real` (the server's hashes, AEAD, HPACK and ClientHello parsers): the digests are equal;
- `bad`: undefined behaviour, each program stopped with its kind of `Er::Ub`;
- `gap`: programs with a value that the semantics refuses. Most are intrinsics the server does not use, slice `==` and `<` (`compare_bytes`),
  the unsizing of a pointer to a struct (`Rc<dyn T>`, `[T; N]::into_iter`), and `Box<dyn FnOnce>`. One is a fault: a read of a packed
  struct's field is called misaligned.

## 7. For the sessions that use this

- **`eff_refines` does not tie `MirEnv`'s addresses to the machine's.** `eff_run` takes the addresses of blocks from `me`'s answer to a call
  with number `SYS_MMAP`, which `io_abs` never reports, so `env_sim` leaves it open. A program that survives a failed allocation then
  has MIR runs that the machine does not make. `env_sim` needs a clause: these answers are the machine's own (`heap::model::answer`,
  the frame addresses of the code, the symbols of the image).
- **`Frame` and `Val` cannot carry a `Box`, a `Vec` or a raw pointer**, so `eff_run` is `Unsup` for a function that takes or returns one. `main`
  takes and returns nothing. For other rows, state entry and exit on `sem_eff::Mem` and `EV`, and use `sem_eff_run::eff_run`.
- `sys::io_got` gives the delivered prefix only. Code that reads a buffer past it has no MIR meaning.

## 7. The subset, and what is outside it

`sem_eff_ok::closed(m, w)` is a static predicate on the dump. The witness `w` lists functions, their reachable blocks, the globals and the
functions that pointers may name, and the types whose values can be read. Each construct of these must have a meaning, and each
function called, dropped or pointed to must be in the list.

- `thm_prog_ok`: a run from a function of a closed set does not end in `Unsup`, for any environment and any number of steps, `strict` or
  not. `thm_eff_run_ok` says it for arguments and memory that name only what the witness lists.
- A call through a fn pointer or a vtable can reach any function that a pointer may name, so all of these are in the set.
- It does not exclude `Ub`, `Panic` or `Env`.
- `sem_eff_okx` decides it for each function and gives every reason, not only the first. `Ok` of the checker implies the predicate.

`scripts/x86-mir.sh` dumps the server and runs `tools/mir-subset`. It walks from `os::main` and leaves out the calls of `panics` that do not
return. The list for each function is in `target/x86-mir/subset.txt`. It is a measurement and not a gate.

16306 functions are reached; pointers name 4325 of them. 607 globals are named. 16257 functions are in the subset and 49 are not. A function
is counted once for each reason it has.

| Reason | Functions | What it needs |
|---|---|---|
| a foreign function, by the C ABI | 37 | one wrapper of SYSCALL in place of libc |
| a thread-local static | 7 | its value when `main` starts |
| a constant that points to a `TypeId` or a foreign static | 3 | a value of a `TypeId`; the foreign symbol's memory |
| an intrinsic: `catch_unwind`, `compare_bytes` | 2 | a leaf that calls a function; a choice of the result's size |
| an unsizing from trait object to trait object | 1 | the target's vtable, from the source's |

- **The set of all 16306 functions is not closed**, so `thm_prog_ok` does not apply to `os::main` yet. It will once the 49 are gone.
- libc's functions get no meaning here. The number is that of functions that call one.
- `os::main` is called by std's runtime, which writes statics and thread-locals first (the current thread, the signal stack). `prog_run` starts
  from the initial values. For a plain static this is an assumption of `prog_run`; for a thread-local there is no meaning.
- The documentation of `compare_bytes` fixes only the sign of the result, so a number would be made up.
- A global whose memory points to a `TypeId` or a foreign static is a dead object. A read of it is `Ub(Pointer)`, though the program's is
  defined. The subset leaves such a global out.
- A type that is called and also made a fn pointer keeps the instance of its call. They differ for `#[track_caller]` functions and virtual
  methods, where the pointer's is a shim.
