//! ct-dump's raw edges (TRUSTED, unverified, decision-free; Task 16, FD-6): for a codegenned instance, every fn
//! instance rustc's collector would reach through an unsizing cast's vtable, a pointer inside a constant or static
//! (thread-local ones included), or an inline-asm `sym` operand
//! (rustc_monomorphize/src/collector.rs: `find_tails_for_unsizing`, `create_mono_items_for_vtable_methods`,
//! `collect_alloc`, mirrored here), without the collector's `should_codegen_locally` filter. That filter drops another
//! crate's non-generic fns, which `items_of_instance` therefore never reports; the dump's `mono[].raw` keeps them.
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{self, CastKind, ConstValue, MentionedItem, Rvalue};
use rustc_middle::traits::{ImplSource, ImplSourceUserDefinedData};
use rustc_middle::ty::adjustment::{CustomCoerceUnsized, PointerCoercion};
use rustc_middle::ty::{self, EarlyBinder, Instance, Ty, TyCtxt, TypingEnv, VtblEntry};
use std::collections::HashSet;

struct Raw<'tcx> {
    tcx: TyCtxt<'tcx>,
    inst: Instance<'tcx>,
    body: Option<&'tcx mir::Body<'tcx>>,
    out: Vec<Instance<'tcx>>,
    seen: HashSet<AllocId>,
}

/// The fns a static's initializer reaches (its pointers, followed through allocations, vtables and other statics).
pub fn static_edges<'tcx>(tcx: TyCtxt<'tcx>, def: rustc_hir::def_id::DefId) -> Vec<Instance<'tcx>> {
    let mut r = Raw { tcx, inst: Instance::mono(tcx, def), body: None, out: Vec::new(), seen: HashSet::new() };
    r.static_init(def);
    r.out
}

/// The vtable and constant-pointer instances of `inst`'s MIR (every block, and the pre-optimization mentions), and its
/// thread-local refs' and inline-asm `sym` operands' targets.
pub fn raw_edges<'tcx>(tcx: TyCtxt<'tcx>, inst: Instance<'tcx>) -> Vec<Instance<'tcx>> {
    let body = tcx.instance_mir(inst.def);
    let mut r = Raw { tcx, inst, body: Some(body), out: Vec::new(), seen: HashSet::new() };
    for m in body.mentioned_items() {
        if let MentionedItem::UnsizeCast { source_ty, target_ty } = m.node {
            let (s, t) = (r.mono(source_ty), r.mono(target_ty));
            r.unsize(s, t);
        }
    }
    for c in body.required_consts() {
        r.constant(c);
    }
    r.visit_body(body);
    r.out
}

/// `find_tails_for_unsizing`.
fn tails<'tcx>(tcx: TyCtxt<'tcx>, s: Ty<'tcx>, t: Ty<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
    let env = TypingEnv::fully_monomorphized();
    match (s.kind(), t.kind()) {
        (&ty::Pat(s, _), &ty::Pat(t, _)) => tails(tcx, s, t),
        (&ty::Ref(_, sp, _), &ty::Ref(_, tp, _) | &ty::RawPtr(tp, _)) | (&ty::RawPtr(sp, _), &ty::RawPtr(tp, _)) => {
            Some(tcx.struct_lockstep_tails_for_codegen(sp, tp, env))
        }
        _ if s.boxed_ty().is_some() && t.boxed_ty().is_some() => {
            Some(tcx.struct_lockstep_tails_for_codegen(s.boxed_ty()?, t.boxed_ty()?, env))
        }
        (&ty::Adt(sd, sa), &ty::Adt(_, ta)) => {
            let lang = tcx.lang_items().coerce_unsized_trait()?;
            let tr = ty::TraitRef::new(tcx, lang, [s, t]);
            let Ok(ImplSource::UserDefined(ImplSourceUserDefinedData { impl_def_id, .. })) =
                tcx.codegen_select_candidate(env.as_query_input(tr)) else { return None };
            let Some(CustomCoerceUnsized::Struct(k)) = tcx.coerce_unsized_info(*impl_def_id).ok()?.custom_kind else { return None };
            let f = &sd.non_enum_variant().fields[k];
            let (fs, ft) = (tcx.normalize_erasing_regions(env, f.ty(tcx, sa)), tcx.normalize_erasing_regions(env, f.ty(tcx, ta)));
            tails(tcx, fs, ft)
        }
        _ => None,
    }
}

/// The pair an unsizing cast from `s` to `t` makes a vtable for: the sized type and the trait object type (`find_tails_for_unsizing`:
/// through references, raw pointers, `Box`, the `CoerceUnsized` structs, and the last fields of the pointees).
pub fn vtable_pair<'tcx>(tcx: TyCtxt<'tcx>, s: Ty<'tcx>, t: Ty<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
    tails(tcx, s, t).filter(|(s, t)| t.is_trait() && !s.is_trait())
}

impl<'tcx> Raw<'tcx> {
    fn mono<T: ty::TypeFoldable<TyCtxt<'tcx>>>(&self, v: T) -> T {
        self.inst.instantiate_mir_and_normalize_erasing_regions(self.tcx, TypingEnv::fully_monomorphized(), EarlyBinder::bind(self.tcx, v))
    }

    fn constant(&mut self, c: &mir::ConstOperand<'tcx>) {
        let k = self.mono(c.const_);
        if let Ok(v) = k.eval(self.tcx, TypingEnv::fully_monomorphized(), c.span) {
            match v {
                ConstValue::Scalar(Scalar::Ptr(p, _)) => self.alloc(p.provenance.alloc_id()),
                ConstValue::Indirect { alloc_id, .. } | ConstValue::Slice { alloc_id, .. } => self.alloc(alloc_id),
                _ => {}
            }
        }
    }

    /// `collect_alloc`, unfiltered; a static is read through its initializer.
    fn alloc(&mut self, id: AllocId) {
        if !self.seen.insert(id) {
            return;
        }
        let tcx = self.tcx;
        match tcx.global_alloc(id) {
            GlobalAlloc::Function { instance } => self.out.push(instance),
            GlobalAlloc::Memory(a) => {
                let ps: Vec<AllocId> = a.inner().provenance().ptrs().values().map(|p| p.alloc_id()).collect();
                ps.into_iter().for_each(|p| self.alloc(p));
            }
            GlobalAlloc::VTable(t, dyn_ty) => {
                let p = dyn_ty.principal().map(|p| tcx.instantiate_bound_regions_with_erased(p));
                self.alloc(tcx.vtable_allocation((t, p)));
            }
            GlobalAlloc::Static(def) => self.static_init(def),
            GlobalAlloc::TypeId { .. } => {}
        }
    }

    /// A static's initializer (thread-local or not; a foreign static has none).
    fn static_init(&mut self, def: rustc_hir::def_id::DefId) {
        if self.tcx.is_foreign_item(def) {
            return;
        }
        if let Ok(a) = self.tcx.eval_static_initializer(def) {
            let ps: Vec<AllocId> = a.inner().provenance().ptrs().values().map(|p| p.alloc_id()).collect();
            ps.into_iter().for_each(|p| self.alloc(p));
        }
    }

    /// `find_tails_for_unsizing` then `create_mono_items_for_vtable_methods`, unfiltered.
    fn unsize(&mut self, s: Ty<'tcx>, t: Ty<'tcx>) {
        let Some((s, t)) = tails(self.tcx, s, t) else { return };
        if !t.is_trait() || s.is_trait() {
            return;
        }
        let ty::Dynamic(preds, ..) = t.kind() else { return };
        if let Some(p) = preds.principal() {
            let tr = self.tcx.instantiate_bound_regions_with_erased(p.with_self_ty(self.tcx, s));
            for e in self.tcx.vtable_entries(tr) {
                if let VtblEntry::Method(i) = e {
                    self.out.push(*i);
                }
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for Raw<'tcx> {
    fn visit_rvalue(&mut self, rv: &Rvalue<'tcx>, loc: mir::Location) {
        match rv {
            Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), op, target) => {
                if let Some(b) = self.body {
                    let (s, t) = (self.mono(op.ty(b, self.tcx)), self.mono(*target));
                    self.unsize(s, t);
                }
            }
            Rvalue::ThreadLocalRef(def) => self.static_init(*def),
            _ => {}
        }
        self.super_rvalue(rv, loc);
    }

    /// Inline asm's `sym` operands: a fn reified as the collector does (`resolve_for_fn_ptr`), a static's initializer.
    fn visit_terminator(&mut self, t: &mir::Terminator<'tcx>, loc: mir::Location) {
        if let mir::TerminatorKind::InlineAsm { operands, .. } = &t.kind {
            for op in operands.iter() {
                match op {
                    mir::InlineAsmOperand::SymFn { value } => {
                        if let ty::FnDef(def, args) = *self.mono(value.const_.ty()).kind() {
                            let r = Instance::resolve_for_fn_ptr(self.tcx, TypingEnv::fully_monomorphized(), def, args);
                            self.out.extend(r);
                        }
                    }
                    mir::InlineAsmOperand::SymStatic { def_id } => self.static_init(*def_id),
                    _ => {}
                }
            }
        }
        self.super_terminator(t, loc);
    }

    fn visit_const_operand(&mut self, c: &mir::ConstOperand<'tcx>, _: mir::Location) {
        self.constant(c);
    }
}
