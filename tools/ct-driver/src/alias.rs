//! `--cfg ct_refs_may_alias`: rustc does not tell LLVM that what a `&T` points to has no alias.
//!
//! The MIR semantics has no aliasing rule (docs/x86/mir.md §2), so machine code that keeps a value read through a `&T` in a register while something is written elsewhere is no refinement of the MIR
//! that reads it again. rustc has flags for `&mut T` and `Box<T>` (`-Zmutable-noalias=no`, `-Zbox-noalias=no`) and none for `&T`: here the attribute is taken off the arguments' ABI. It is taken off an
//! argument passed by pointer to a copy too: with it LLVM reads the copy after it has written through a pointer from the heap. MIR has the copy as an object of its own, but that no pointer in memory
//! leads to it would have to be said of every state. It stays on the place for a result, which the refinement has as a part of the caller's frame that MIR does not see.
//! Nothing trusts this file for it: the executable is what is checked (crates/x86).
//!
//! The same flag keeps the allocator's entry points (`__rust_alloc` and the others, which `#[global_allocator]` puts in the executable's own crate) from being inlined there: a call of one is a
//! single step of the MIR semantics, and `__rust_realloc` inlined is an allocation, a copy and a release at once. In the other crates they are calls already.
//!
//! And an argument that a function hands on, `g(move _1)`, is handed on as a copy. In the MIR semantics the callee's local is an object beside the caller's, which stays as it is (docs/x86/mir.md §1). Where such an
//! argument is passed by pointer, rustc hands on the pointer that the function got itself: one place in memory for two objects that are both there. For `g(copy _1)` it makes the copy that the semantics speaks of. The two have
//! one meaning in the semantics, so the MIR that is dumped says the same either way.
use rustc_hir::attrs::InlineAttr;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrs;
use rustc_middle::mir::{Body, Operand, TerminatorKind};
use rustc_middle::ty::layout::FnAbiError;
use rustc_middle::ty::{Instance, List, PolyFnSig, PseudoCanonicalInput, Ty, TyCtxt};
use rustc_middle::util::Providers;
use rustc_session::Session;
use rustc_target::callconv::{ArgAttribute, ArgAttributes, FnAbi, PassMode};
use std::sync::OnceLock;

type Abi<'t> = Result<&'t FnAbi<'t, Ty<'t>>, &'t FnAbiError<'t>>;
type OfInst = for<'t> fn(TyCtxt<'t>, PseudoCanonicalInput<'t, (Instance<'t>, &'t List<Ty<'t>>)>) -> Abi<'t>;
type OfPtr = for<'t> fn(TyCtxt<'t>, PseudoCanonicalInput<'t, (PolyFnSig<'t>, &'t List<Ty<'t>>)>) -> Abi<'t>;

type Attrs = for<'t> fn(TyCtxt<'t>, LocalDefId) -> CodegenFnAttrs;

type Mir = for<'t> fn(TyCtxt<'t>, LocalDefId) -> &'t Body<'t>;
type ExtMir = for<'t> fn(TyCtxt<'t>, DefId) -> &'t Body<'t>;

static MIR: OnceLock<Mir> = OnceLock::new();
static EXT_MIR: OnceLock<ExtMir> = OnceLock::new();
static ATTRS: OnceLock<Attrs> = OnceLock::new();
static OF_INST: OnceLock<OfInst> = OnceLock::new();
static OF_PTR: OnceLock<OfPtr> = OnceLock::new();

/// Whether the arguments of rustc have the flag.
pub fn asked(args: &[String]) -> bool {
    args.windows(2).any(|w| w[0] == "--cfg" && w[1] == "ct_refs_may_alias") || args.iter().any(|a| a == "--cfg=ct_refs_may_alias")
}

fn off(a: &mut ArgAttributes) {
    a.regular.remove(ArgAttribute::NoAlias);
}

fn strip<'t>(tcx: TyCtxt<'t>, r: Abi<'t>) -> Abi<'t> {
    r.map(|f| {
        let mut g = f.clone();
        for a in g.args.iter_mut() {
            match &mut a.mode {
                PassMode::Direct(x) => off(x),
                PassMode::Pair(x, y) => {
                    off(x);
                    off(y);
                }
                PassMode::Indirect { attrs, meta_attrs, .. } => {
                    off(attrs);
                    if let Some(m) = meta_attrs { off(m); }
                }
                PassMode::Ignore | PassMode::Cast { .. } => {}
            }
        }
        &*tcx.arena.alloc(g)
    })
}

/// The body where every call copies the arguments of the function that it hands on.
fn copied<'t>(tcx: TyCtxt<'t>, b: &'t Body<'t>) -> &'t Body<'t> {
    let n = b.arg_count;
    let ours = |o: &Operand<'t>| matches!(o, Operand::Move(p) if (1..=n).contains(&p.local.as_usize()));
    let has = |k: &TerminatorKind<'t>| matches!(k, TerminatorKind::Call { args, .. } if args.iter().any(|a| ours(&a.node)));
    if !b.basic_blocks.iter().any(|x| x.terminator.as_ref().is_some_and(|t| has(&t.kind))) { return b; }
    let mut r = b.clone();
    for x in r.basic_blocks.as_mut_preserves_cfg().iter_mut() {
        if let Some(TerminatorKind::Call { args, .. }) = x.terminator.as_mut().map(|t| &mut t.kind) {
            for a in args.iter_mut() { if let (true, Operand::Move(p)) = (ours(&a.node), &a.node) { a.node = Operand::Copy(*p); } }
        }
    }
    tcx.arena.alloc(r)
}

/// `Config::override_queries`.
pub fn queries(_: &Session, p: &mut Providers) {
    let _ = OF_INST.set(p.queries.fn_abi_of_instance_no_deduced_attrs);
    let _ = OF_PTR.set(p.queries.fn_abi_of_fn_ptr);
    let _ = ATTRS.set(p.queries.codegen_fn_attrs);
    let _ = MIR.set(p.queries.optimized_mir);
    let _ = EXT_MIR.set(p.extern_queries.optimized_mir);
    // (a generic body of another crate too, whose code is made here)
    p.queries.optimized_mir = |tcx, d| copied(tcx, MIR.get().expect("set above")(tcx, d));
    p.extern_queries.optimized_mir = |tcx, d| copied(tcx, EXT_MIR.get().expect("set above")(tcx, d));
    p.queries.codegen_fn_attrs = |tcx, d| {
        let mut a = ATTRS.get().expect("set above")(tcx, d);
        let name = tcx.opt_item_name(d.to_def_id());
        if name.is_some_and(|n| ["__rust_alloc", "__rust_dealloc", "__rust_realloc", "__rust_alloc_zeroed"].contains(&n.as_str())) { a.inline = InlineAttr::Never; }
        a
    };
    // `fn_abi_of_instance_raw` starts from the first of the two
    p.queries.fn_abi_of_instance_no_deduced_attrs = |tcx, k| strip(tcx, OF_INST.get().expect("set above")(tcx, k));
    p.queries.fn_abi_of_fn_ptr = |tcx, k| strip(tcx, OF_PTR.get().expect("set above")(tcx, k));
}
