//! E9's view of a dump (Task 16, FD-6; review I5): exactly what E9 reads of the MIR crate and of E9's record, with
//! every `Vec` (byte strings included) as its `Seq` and the payloads E9 never reads (spans, raw `Json`, operators)
//! dropped. `lemma_crate_func` and `lemma_e9_func` prove that any two decodings of `jeq` JSON values have the same
//! views; `e9_cong*` prove that E9's spec gives the same verdict on equal views.
#[allow(unused_imports)]
use crate::e9_rec::*;
#[allow(unused_imports)]
use crate::json::*;
#[cfg(verus_keep_ghost)]
use crate::json_inj::{jeq, jeqf, jeqs};
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::schema::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the MIR view

pub enum ProjV { Deref, Field(Ty), Index, ConstIndex, Downcast, Other }

pub struct PlaceV { pub local: Local, pub proj: Seq<ProjV> }

pub enum OpV { Copy(PlaceV), Move(PlaceV), Const(Ty), Other }

/// A cast's kind: a `ReifyFnPointer` or `ClosureFnPointer` coercion, or anything else.
pub enum CastV { Reify, ClosureFnPtr, Other }

/// An rvalue: its operands as `rv_ops` reads them (`Bin` for both binary forms), an aggregate's closure def.
pub enum RvV { Agg(Option<DefId>, Seq<OpV>), Bin(OpV, OpV), Cast(CastV, OpV), Repeat(OpV), Un(OpV), Use(OpV), Unknown, Other }

pub enum StmtV { Assign(PlaceV, RvV), Unknown, Other }

/// A terminator: a call's callee, arguments and whether it returns (`target`), and the other kinds by tag.
pub enum TermV {
    Call(OpV, Seq<OpV>, bool), SwitchInt(OpV), Assert(OpV), Drop, Resume, Goto, Return, Unreachable, InlineAsm, Unknown, Other,
}

pub struct BlockV { pub stmts: Seq<StmtV>, pub term: TermV }

pub struct BodyV { pub blocks: Seq<BlockV>, pub locals: Seq<Ty> }

/// A rigid type, by what E9 reads of it.
pub enum RigidV { FnDef, FnPtr, Closure(DefId), Tuple(nat), Ref(Ty), Array(Ty), Slice(Ty), Other }

pub struct InstV {
    pub id: InstanceDef, pub def: DefId, pub name: Seq<u8>, pub key: Seq<u8>, pub krate: Seq<u8>, pub item: bool,
    pub body: Option<BodyV>, pub sig: Option<Seq<Ty>>,
}

pub struct CrateV { pub name: Seq<u8>, pub insts: Seq<InstV>, pub calls: Seq<(Ty, Option<InstanceDef>)>, pub tys: Seq<(Ty, Option<RigidV>)> }

pub open spec fn proj_v(e: ProjectionElem) -> ProjV {
    match e {
        ProjectionElem::Deref => ProjV::Deref,
        ProjectionElem::Field(_, t) => ProjV::Field(t),
        ProjectionElem::Index(_) => ProjV::Index,
        ProjectionElem::ConstantIndex { .. } => ProjV::ConstIndex,
        ProjectionElem::Downcast(_) => ProjV::Downcast,
        _ => ProjV::Other,
    }
}

pub open spec fn place_v(p: Place) -> PlaceV { PlaceV { local: p.local, proj: p.projection@.map_values(|e: ProjectionElem| proj_v(e)) } }

pub open spec fn op_v(o: Operand) -> OpV {
    match o {
        Operand::Copy(p) => OpV::Copy(place_v(p)),
        Operand::Move(p) => OpV::Move(place_v(p)),
        Operand::Constant(c) => OpV::Const(c.const_.ty),
        _ => OpV::Other,
    }
}

pub open spec fn ops_v(os: Seq<Operand>) -> Seq<OpV> { os.map_values(|o: Operand| op_v(o)) }

pub open spec fn cast_v(k: CastKind) -> CastV {
    match k {
        CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_)) => CastV::Reify,
        CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_)) => CastV::ClosureFnPtr,
        _ => CastV::Other,
    }
}

pub open spec fn rv_v(rv: Rvalue) -> RvV {
    match rv {
        Rvalue::Aggregate(k, os) => RvV::Agg(match k { AggregateKind::Closure(d, _) => Some(d), _ => None }, ops_v(os@)),
        Rvalue::BinaryOp(_, a, b) => RvV::Bin(op_v(a), op_v(b)),
        Rvalue::CheckedBinaryOp(_, a, b) => RvV::Bin(op_v(a), op_v(b)),
        Rvalue::Cast(k, a, _) => RvV::Cast(cast_v(k), op_v(a)),
        Rvalue::Repeat(a, _) => RvV::Repeat(op_v(a)),
        Rvalue::UnaryOp(_, a) => RvV::Un(op_v(a)),
        Rvalue::Use(a, _) => RvV::Use(op_v(a)),
        Rvalue::Unknown(_) => RvV::Unknown,
        _ => RvV::Other,
    }
}

pub open spec fn stmt_v(s: Statement) -> StmtV {
    match s.kind {
        StatementKind::Assign(p, rv) => StmtV::Assign(place_v(p), rv_v(rv)),
        StatementKind::Unknown(_) => StmtV::Unknown,
        _ => StmtV::Other,
    }
}

pub open spec fn term_v(t: TerminatorKind) -> TermV {
    match t {
        TerminatorKind::Call { func, args, target, .. } => TermV::Call(op_v(func), ops_v(args@), target is Some),
        TerminatorKind::SwitchInt { discr, .. } => TermV::SwitchInt(op_v(discr)),
        TerminatorKind::Assert { cond, .. } => TermV::Assert(op_v(cond)),
        TerminatorKind::Drop { .. } => TermV::Drop,
        TerminatorKind::Resume => TermV::Resume,
        TerminatorKind::Goto { .. } => TermV::Goto,
        TerminatorKind::Return => TermV::Return,
        TerminatorKind::Unreachable => TermV::Unreachable,
        TerminatorKind::InlineAsm { .. } => TermV::InlineAsm,
        TerminatorKind::Unknown(_) => TermV::Unknown,
        TerminatorKind::Abort => TermV::Other,
    }
}

pub open spec fn block_v(b: BasicBlock) -> BlockV {
    BlockV { stmts: b.statements@.map_values(|s: Statement| stmt_v(s)), term: term_v(b.terminator.kind) }
}

pub open spec fn body_v(b: Body) -> BodyV {
    BodyV { blocks: b.blocks@.map_values(|k: BasicBlock| block_v(k)), locals: b.locals@.map_values(|l: LocalDecl| l.ty) }
}

pub open spec fn rigid_v(r: RigidTy) -> RigidV {
    match r {
        RigidTy::FnDef(_, _) => RigidV::FnDef,
        RigidTy::FnPtr(_) => RigidV::FnPtr,
        RigidTy::Closure(d, _) => RigidV::Closure(d),
        RigidTy::Tuple(ts) => RigidV::Tuple(ts@.len()),
        RigidTy::Ref(_, u, _) => RigidV::Ref(u),
        RigidTy::Array(e, _) => RigidV::Array(e),
        RigidTy::Slice(e) => RigidV::Slice(e),
        _ => RigidV::Other,
    }
}

pub open spec fn tykind_v(k: TyKind) -> Option<RigidV> { match k { TyKind::RigidTy(r) => Some(rigid_v(r)), _ => None } }

pub open spec fn inst_v(i: Inst) -> InstV {
    InstV {
        id: i.id, def: i.def, name: i.name@, key: i.key@, krate: i.krate@, item: i.kind is Item,
        body: match i.body { Some(b) => Some(body_v(b)), None => None },
        sig: match i.fn_sig { Some(s) => Some(s.inputs_and_output@), None => None },
    }
}

pub open spec fn crate_v(m: MirCrate) -> CrateV {
    CrateV {
        name: m.crate_name@,
        insts: m.insts@.map_values(|i: Inst| inst_v(i)),
        calls: m.calls@.map_values(|c: Call| (c.fn_ty, c.resolved)),
        tys: m.tys@.map_values(|t: TyRow| (t.id, tykind_v(t.kind))),
    }
}

// ------------------------------------------------------------------ the record's view

pub struct ExpnV { pub kind: Seq<u8>, pub mac: Option<Seq<u8>>, pub krate: Option<Seq<u8>> }

pub struct SiteV { pub file: Seq<u8>, pub off: usize }

pub struct CfgV { pub kind: Seq<u8>, pub pred: Option<Seq<u8>>, pub expn: Option<Seq<ExpnV>>, pub site: Option<SiteV> }

pub struct LexV { pub file: Seq<u8>, pub off: usize, pub ident: Seq<u8>, pub next: Seq<u8>, pub group: Option<Seq<u8>>, pub mac: Option<Seq<u8>> }

pub struct CrateRowV { pub name: Seq<u8>, pub src: Seq<u8> }

pub struct ExpnRowV {
    pub id: usize, pub kind: Seq<u8>, pub mac: Option<Seq<u8>>, pub krate: Option<Seq<u8>>, pub mhash: Option<Seq<u8>>, pub parent: Option<usize>,
    pub site: Option<SiteV>,
}

pub struct MacroRowV { pub hash: Seq<u8>, pub krate: Seq<u8>, pub path: Seq<u8>, pub loaded: Seq<u8>, pub builtin: bool, pub body: Option<Seq<u8>> }

pub struct MarkV {
    pub def: DefId, pub hash: Seq<u8>, pub path: Seq<u8>, pub parent: Option<DefId>, pub kind: Seq<u8>,
    pub expn: Option<Seq<ExpnV>>, pub attrs: Option<Seq<Seq<u8>>>, pub cfgs: Option<Seq<CfgV>>, pub self_adt: Option<DefId>,
}

pub struct MonoV {
    pub inst: InstanceDef, pub entry: bool, pub uses: Option<Seq<InstanceDef>>, pub mentions: Option<Seq<InstanceDef>>,
    pub raw: Seq<InstanceDef>, pub statics: Seq<DefId>,
}

pub struct StaticV { pub def: DefId, pub path: Seq<u8>, pub tls: bool, pub raw: Seq<InstanceDef> }

pub struct AsmV { pub def: DefId, pub path: Seq<u8> }

pub struct E9V {
    pub share_generics: bool, pub mono: Seq<MonoV>, pub statics: Seq<StaticV>, pub asm: Seq<AsmV>, pub reifies: Seq<ReifyRow>,
    pub marks: Seq<MarkV>, pub lex: Seq<LexV>, pub crates: Seq<CrateRowV>, pub expns: Seq<ExpnRowV>, pub macros: Seq<MacroRowV>,
    pub args: Seq<Seq<u8>>,
}

/// One dump of an E9 run, as E9 reads it.
pub struct DumpV { pub m: CrateV, pub e: E9V }

pub open spec fn ostr(x: Option<Vec<u8>>) -> Option<Seq<u8>> { match x { Some(v) => Some(v@), None => None } }

pub open spec fn expn_v(x: Expn) -> ExpnV { ExpnV { kind: x.kind@, mac: ostr(x.mac), krate: ostr(x.krate) } }

pub open spec fn expns_v(x: Option<Vec<Expn>>) -> Option<Seq<ExpnV>> {
    match x { Some(v) => Some(v@.map_values(|e: Expn| expn_v(e))), None => None }
}

pub open spec fn site_v(s: Option<Site>) -> Option<SiteV> { match s { Some(x) => Some(SiteV { file: x.file@, off: x.off }), None => None } }

pub open spec fn cfg_v(c: CfgRec) -> CfgV { CfgV { kind: c.kind@, pred: ostr(c.pred), expn: expns_v(c.expn), site: site_v(c.site) } }

pub open spec fn lex_v(l: LexRow) -> LexV { LexV { file: l.file@, off: l.off, ident: l.ident@, next: l.next@, group: ostr(l.group), mac: ostr(l.mac) } }

pub open spec fn crate_row_v(c: CrateRow) -> CrateRowV { CrateRowV { name: c.name@, src: c.src@ } }

pub open spec fn expn_row_v(x: ExpnRow) -> ExpnRowV {
    ExpnRowV { id: x.id, kind: x.kind@, mac: ostr(x.mac), krate: ostr(x.krate), mhash: ostr(x.mhash), parent: x.parent, site: site_v(x.site) }
}

pub open spec fn macro_row_v(m: MacroRow) -> MacroRowV {
    MacroRowV { hash: m.hash@, krate: m.krate@, path: m.path@, loaded: m.loaded@, builtin: m.builtin, body: ostr(m.body) }
}

pub open spec fn mark_v(r: Mark) -> MarkV {
    MarkV {
        def: r.def, hash: r.hash@, path: r.path@, parent: r.parent, kind: r.kind@, expn: expns_v(r.expn),
        attrs: match r.attrs { Some(v) => Some(v@.map_values(|a: Vec<u8>| a@)), None => None },
        cfgs: match r.cfgs { Some(v) => Some(v@.map_values(|c: CfgRec| cfg_v(c))), None => None },
        self_adt: r.self_adt,
    }
}

pub open spec fn oids(x: Option<Vec<usize>>) -> Option<Seq<usize>> { match x { Some(v) => Some(v@), None => None } }

pub open spec fn mono_v(r: MonoRow) -> MonoV {
    MonoV { inst: r.inst, entry: r.entry, uses: oids(r.uses), mentions: oids(r.mentions), raw: r.raw@, statics: r.statics@ }
}

pub open spec fn static_v(r: StaticRow) -> StaticV { StaticV { def: r.def, path: r.path@, tls: r.tls, raw: r.raw@ } }

pub open spec fn asm_v(r: AsmRow) -> AsmV { AsmV { def: r.def, path: r.path@ } }

pub open spec fn e9_v(e: E9Rec) -> E9V {
    E9V {
        share_generics: e.share_generics,
        mono: e.mono@.map_values(|r: MonoRow| mono_v(r)),
        statics: e.statics@.map_values(|r: StaticRow| static_v(r)),
        asm: e.asm@.map_values(|r: AsmRow| asm_v(r)),
        reifies: e.reifies@,
        marks: e.marks@.map_values(|r: Mark| mark_v(r)),
        lex: e.lex@.map_values(|l: LexRow| lex_v(l)),
        crates: e.crates@.map_values(|c: CrateRow| crate_row_v(c)),
        expns: e.expns@.map_values(|x: ExpnRow| expn_row_v(x)),
        macros: e.macros@.map_values(|m: MacroRow| macro_row_v(m)),
        args: e.args@.map_values(|a: Vec<u8>| a@),
    }
}

// ------------------------------------------------------------------ JSON equality up to views, by position

proof fn lemma_jeqs(s: Seq<Json>, t: Seq<Json>)
    requires jeqs(s, t),
    ensures s.len() == t.len(), forall|i: int| 0 <= i < s.len() ==> jeq(#[trigger] s[i], t[i]),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_jeqs(s.drop_first(), t.drop_first());
        assert forall|i: int| 0 <= i < s.len() implies jeq(#[trigger] s[i], t[i]) by {
            if i > 0 { assert(s.drop_first()[i - 1] == s[i] && t.drop_first()[i - 1] == t[i]); }
        }
    }
}

proof fn lemma_jeqf(s: Seq<(Vec<u8>, Json)>, t: Seq<(Vec<u8>, Json)>)
    requires jeqf(s, t),
    ensures s.len() == t.len(), forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0@ == t[i].0@ && jeq(s[i].1, t[i].1),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_jeqf(s.drop_first(), t.drop_first());
        assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).0@ == t[i].0@ && jeq(s[i].1, t[i].1) by {
            if i > 0 { assert(s.drop_first()[i - 1] == s[i] && t.drop_first()[i - 1] == t[i]); }
        }
    }
}

/// `jeq` objects: the same size, keys and `jeq` fields.
pub proof fn lemma_obj(a: Json, b: Json)
    requires jeq(a, b), a is Obj,
    ensures b is Obj, members(a).len() == members(b).len(),
        forall|i: int| 0 <= i < members(a).len() ==> #[trigger] key(a, i) == key(b, i) && jeq(fld(a, i), fld(b, i)),
{
    lemma_jeqf(a->Obj_0@, b->Obj_0@);
}

/// `jeq` arrays: the same length and `jeq` items.
pub proof fn lemma_arr(a: Json, b: Json)
    requires jeq(a, b), a is Arr,
    ensures b is Arr, items(a).len() == items(b).len(), forall|i: int| 0 <= i < items(a).len() ==> jeq(#[trigger] items(a)[i], items(b)[i]),
{
    lemma_jeqs(a->Arr_0@, b->Arr_0@);
}

/// `jeq` enum encodings: the same tag, unit-ness and (for a payload) `jeq` payloads.
pub proof fn lemma_enum(a: Json, b: Json)
    requires jeq(a, b), is_enum(a),
    ensures is_enum(b), tag(a) == tag(b), unit(a) == unit(b), !unit(a) ==> jeq(fld(a, 0), fld(b, 0)),
{
    if a is Obj { lemma_obj(a, b); }
}

proof fn lemma_usize(a: Json, b: Json, x: usize, y: usize)
    requires jeq(a, b), decode_usize(a, x), decode_usize(b, y),
    ensures x == y,
{}

proof fn lemma_opt_usize(a: Json, b: Json, x: Option<usize>, y: Option<usize>)
    requires jeq(a, b), decode_opt_usize(a, x), decode_opt_usize(b, y),
    ensures x == y,
{}

proof fn lemma_str(a: Json, b: Json, x: Vec<u8>, y: Vec<u8>)
    requires jeq(a, b), decode_str(a, x), decode_str(b, y),
    ensures x@ == y@,
{}

proof fn lemma_ostr(a: Json, b: Json, x: Option<Vec<u8>>, y: Option<Vec<u8>>)
    requires jeq(a, b), decode_opt_str(a, x), decode_opt_str(b, y),
    ensures ostr(x) == ostr(y),
{}

proof fn lemma_usizes(a: Json, b: Json, x: Seq<usize>, y: Seq<usize>)
    requires jeq(a, b), decode_list(a, x, |j: Json, v: usize| decode_usize(j, v)), decode_list(b, y, |j: Json, v: usize| decode_usize(j, v)),
    ensures x == y,
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by { lemma_usize(items(a)[i], items(b)[i], x[i], y[i]); }
    assert(x =~= y);
}

// ------------------------------------------------------------------ the MIR decoders, functional up to views

proof fn lemma_place(a: Json, b: Json, x: Place, y: Place)
    requires jeq(a, b), decode_place(a, x), decode_place(b, y),
    ensures place_v(x) == place_v(y),
{
    lemma_obj(a, b);
    let (pa, pb) = (fld(a, 1), fld(b, 1));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.projection@.len() implies proj_v(x.projection@[i]) == proj_v(y.projection@[i]) by {
        let (ea, eb) = (items(pa)[i], items(pb)[i]);
        assert(decode_projection_elem(ea, x.projection@[i]) && decode_projection_elem(eb, y.projection@[i]));
        lemma_enum(ea, eb);
        if !unit(ea) && fld(ea, 0) is Arr { lemma_arr(fld(ea, 0), fld(eb, 0)); }
    }
    assert(x.projection@.map_values(|e: ProjectionElem| proj_v(e)) =~= y.projection@.map_values(|e: ProjectionElem| proj_v(e)));
}

proof fn lemma_const(a: Json, b: Json, x: ConstOperand, y: ConstOperand)
    requires jeq(a, b), decode_const_operand(a, x), decode_const_operand(b, y),
    ensures x.const_.ty == y.const_.ty,
{
    lemma_obj(a, b);
    lemma_obj(fld(a, 2), fld(b, 2));
}

proof fn lemma_op(a: Json, b: Json, x: Operand, y: Operand)
    requires jeq(a, b), decode_operand(a, x), decode_operand(b, y),
    ensures op_v(x) == op_v(y),
{
    lemma_enum(a, b);
    match (x, y) {
        (Operand::Copy(p), Operand::Copy(q)) => lemma_place(fld(a, 0), fld(b, 0), p, q),
        (Operand::Move(p), Operand::Move(q)) => lemma_place(fld(a, 0), fld(b, 0), p, q),
        (Operand::Constant(p), Operand::Constant(q)) => lemma_const(fld(a, 0), fld(b, 0), p, q),
        _ => {},
    }
}

proof fn lemma_ops(a: Json, b: Json, x: Seq<Operand>, y: Seq<Operand>)
    requires jeq(a, b), decode_operands(a, x), decode_operands(b, y),
    ensures ops_v(x) == ops_v(y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies op_v(x[i]) == op_v(y[i]) by { lemma_op(items(a)[i], items(b)[i], x[i], y[i]); }
    assert(ops_v(x) =~= ops_v(y));
}

proof fn lemma_cast(a: Json, b: Json, x: CastKind, y: CastKind)
    requires jeq(a, b), decode_cast_kind(a, x), decode_cast_kind(b, y),
    ensures cast_v(x) == cast_v(y),
{
    lemma_enum(a, b);
    match (x, y) {
        (CastKind::PointerCoercion(c), CastKind::PointerCoercion(d)) => {
            lemma_enum(fld(a, 0), fld(b, 0));
            assert(decode_pointer_coercion(fld(a, 0), c) && decode_pointer_coercion(fld(b, 0), d));
        },
        _ => {},
    }
}

proof fn lemma_agg(a: Json, b: Json, x: AggregateKind, y: AggregateKind)
    requires jeq(a, b), decode_aggregate_kind(a, x), decode_aggregate_kind(b, y),
    ensures (match x { AggregateKind::Closure(d, _) => Some(d), _ => None::<DefId> })
        == (match y { AggregateKind::Closure(d, _) => Some(d), _ => None::<DefId> }),
{
    lemma_enum(a, b);
    if !unit(a) && fld(a, 0) is Arr { lemma_arr(fld(a, 0), fld(b, 0)); }
}

proof fn lemma_rv(a: Json, b: Json, x: Rvalue, y: Rvalue)
    requires jeq(a, b), decode_rvalue(a, x), decode_rvalue(b, y),
    ensures rv_v(x) == rv_v(y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    match (x, y) {
        (Rvalue::Aggregate(k1, o1), Rvalue::Aggregate(k2, o2)) => {
            lemma_agg(at(p, 0), at(q, 0), k1, k2);
            lemma_ops(at(p, 1), at(q, 1), o1@, o2@);
        },
        (Rvalue::BinaryOp(_, a1, b1), Rvalue::BinaryOp(_, a2, b2)) => {
            lemma_op(at(p, 1), at(q, 1), a1, a2);
            lemma_op(at(p, 2), at(q, 2), b1, b2);
        },
        (Rvalue::CheckedBinaryOp(_, a1, b1), Rvalue::CheckedBinaryOp(_, a2, b2)) => {
            lemma_op(at(p, 1), at(q, 1), a1, a2);
            lemma_op(at(p, 2), at(q, 2), b1, b2);
        },
        (Rvalue::Cast(k1, a1, _), Rvalue::Cast(k2, a2, _)) => {
            lemma_cast(at(p, 0), at(q, 0), k1, k2);
            lemma_op(at(p, 1), at(q, 1), a1, a2);
        },
        (Rvalue::Repeat(a1, _), Rvalue::Repeat(a2, _)) => lemma_op(at(p, 0), at(q, 0), a1, a2),
        (Rvalue::UnaryOp(_, a1), Rvalue::UnaryOp(_, a2)) => lemma_op(at(p, 1), at(q, 1), a1, a2),
        (Rvalue::Use(a1, _), Rvalue::Use(a2, _)) => lemma_op(at(p, 0), at(q, 0), a1, a2),
        _ => {},
    }
}

proof fn lemma_stmt(a: Json, b: Json, x: Statement, y: Statement)
    requires jeq(a, b), decode_statement(a, x), decode_statement(b, y),
    ensures stmt_v(x) == stmt_v(y),
{
    lemma_obj(a, b);
    let (k1, k2) = (fld(a, 0), fld(b, 0));
    lemma_enum(k1, k2);
    let (p, q) = (fld(k1, 0), fld(k2, 0));
    if !unit(k1) && p is Arr { lemma_arr(p, q); }
    match (x.kind, y.kind) {
        (StatementKind::Assign(p1, r1), StatementKind::Assign(p2, r2)) => {
            lemma_place(at(p, 0), at(q, 0), p1, p2);
            lemma_rv(at(p, 1), at(q, 1), r1, r2);
        },
        _ => {},
    }
}

proof fn lemma_term(a: Json, b: Json, x: TerminatorKind, y: TerminatorKind)
    requires jeq(a, b), decode_terminator_kind(a, x), decode_terminator_kind(b, y),
    ensures term_v(x) == term_v(y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (TerminatorKind::Call { func: f1, args: a1, target: t1, .. }, TerminatorKind::Call { func: f2, args: a2, target: t2, .. }) => {
            lemma_op(fld(p, 0), fld(q, 0), f1, f2);
            lemma_ops(fld(p, 1), fld(q, 1), a1@, a2@);
            lemma_opt_usize(fld(p, 3), fld(q, 3), t1, t2);
        },
        (TerminatorKind::SwitchInt { discr: d1, .. }, TerminatorKind::SwitchInt { discr: d2, .. }) => lemma_op(fld(p, 0), fld(q, 0), d1, d2),
        (TerminatorKind::Assert { cond: c1, .. }, TerminatorKind::Assert { cond: c2, .. }) => lemma_op(fld(p, 0), fld(q, 0), c1, c2),
        _ => {},
    }
}

proof fn lemma_block(a: Json, b: Json, x: BasicBlock, y: BasicBlock)
    requires jeq(a, b), decode_basic_block(a, x), decode_basic_block(b, y),
    ensures block_v(x) == block_v(y),
{
    lemma_obj(a, b);
    let (sa, sb) = (fld(a, 0), fld(b, 0));
    lemma_arr(sa, sb);
    assert forall|i: int| 0 <= i < x.statements@.len() implies stmt_v(x.statements@[i]) == stmt_v(y.statements@[i]) by {
        lemma_stmt(items(sa)[i], items(sb)[i], x.statements@[i], y.statements@[i]);
    }
    assert(x.statements@.map_values(|s: Statement| stmt_v(s)) =~= y.statements@.map_values(|s: Statement| stmt_v(s)));
    let (ta, tb) = (fld(a, 1), fld(b, 1));
    lemma_obj(ta, tb);
    lemma_term(fld(ta, 0), fld(tb, 0), x.terminator.kind, y.terminator.kind);
}

proof fn lemma_body(a: Json, b: Json, x: Body, y: Body)
    requires jeq(a, b), decode_body(a, x), decode_body(b, y),
    ensures body_v(x) == body_v(y),
{
    lemma_obj(a, b);
    let (ba, bb) = (fld(a, 0), fld(b, 0));
    lemma_arr(ba, bb);
    assert forall|i: int| 0 <= i < x.blocks@.len() implies block_v(x.blocks@[i]) == block_v(y.blocks@[i]) by {
        lemma_block(items(ba)[i], items(bb)[i], x.blocks@[i], y.blocks@[i]);
    }
    assert(x.blocks@.map_values(|k: BasicBlock| block_v(k)) =~= y.blocks@.map_values(|k: BasicBlock| block_v(k)));
    let (la, lb) = (fld(a, 1), fld(b, 1));
    lemma_arr(la, lb);
    assert forall|i: int| 0 <= i < x.locals@.len() implies x.locals@[i].ty == y.locals@[i].ty by {
        let (ea, eb) = (items(la)[i], items(lb)[i]);
        assert(decode_local_decl(ea, x.locals@[i]) && decode_local_decl(eb, y.locals@[i]));
        lemma_obj(ea, eb);
    }
    assert(x.locals@.map_values(|l: LocalDecl| l.ty) =~= y.locals@.map_values(|l: LocalDecl| l.ty));
}

proof fn lemma_rigid(a: Json, b: Json, x: RigidTy, y: RigidTy)
    requires jeq(a, b), decode_rigid_ty(a, x), decode_rigid_ty(b, y),
    ensures rigid_v(x) == rigid_v(y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    match (x, y) {
        (RigidTy::Tuple(t1), RigidTy::Tuple(t2)) => { lemma_arr(p, q); },
        _ => {},
    }
}

proof fn lemma_tykind(a: Json, b: Json, x: TyKind, y: TyKind)
    requires jeq(a, b), decode_ty_kind(a, x), decode_ty_kind(b, y),
    ensures tykind_v(x) == tykind_v(y),
{
    lemma_enum(a, b);
    match (x, y) {
        (TyKind::RigidTy(r1), TyKind::RigidTy(r2)) => lemma_rigid(fld(a, 0), fld(b, 0), r1, r2),
        _ => {},
    }
}

proof fn lemma_inst(a: Json, b: Json, x: Inst, y: Inst)
    requires jeq(a, b), decode_inst(a, x), decode_inst(b, y),
    ensures inst_v(x) == inst_v(y),
{
    lemma_obj(a, b);
    lemma_enum(fld(a, 7), fld(b, 7));
    if x.body is Some && y.body is Some { lemma_body(fld(a, 8), fld(b, 8), x.body->Some_0, y.body->Some_0); }
    if x.fn_sig is Some && y.fn_sig is Some {
        let (sa, sb) = (fld(a, 9), fld(b, 9));
        lemma_obj(sa, sb);
        lemma_usizes(fld(sa, 0), fld(sb, 0), x.fn_sig->Some_0.inputs_and_output@, y.fn_sig->Some_0.inputs_and_output@);
    }
}

/// **`decode_crate` is functional up to views** on what E9 reads (`crate_v`: the crate name; each instance's id,
/// def, name, key, crate, whether it is an `Item`, body (blocks' statements and terminators, locals' types) and
/// signature types; the `calls` rows' callee type and resolution; the `tys` rows' rigid kinds), for any two `jeq`
/// JSON values.
pub proof fn lemma_crate_func(a: Json, b: Json, x: MirCrate, y: MirCrate)
    requires jeq(a, b), decode_crate(a, x), decode_crate(b, y),
    ensures crate_v(x) == crate_v(y),
{
    lemma_obj(a, b);
    let (ia, ib) = (fld(a, 2), fld(b, 2));
    lemma_arr(ia, ib);
    assert forall|i: int| 0 <= i < x.insts@.len() implies inst_v(x.insts@[i]) == inst_v(y.insts@[i]) by {
        lemma_inst(items(ia)[i], items(ib)[i], x.insts@[i], y.insts@[i]);
    }
    assert(x.insts@.map_values(|i: Inst| inst_v(i)) =~= y.insts@.map_values(|i: Inst| inst_v(i)));
    let (ca, cb) = (fld(a, 3), fld(b, 3));
    lemma_arr(ca, cb);
    assert forall|i: int| 0 <= i < x.calls@.len() implies (x.calls@[i].fn_ty, x.calls@[i].resolved) == (y.calls@[i].fn_ty, y.calls@[i].resolved) by {
        let (ea, eb) = (items(ca)[i], items(cb)[i]);
        assert(decode_call(ea, x.calls@[i]) && decode_call(eb, y.calls@[i]));
        lemma_obj(ea, eb);
    }
    assert(x.calls@.map_values(|c: Call| (c.fn_ty, c.resolved)) =~= y.calls@.map_values(|c: Call| (c.fn_ty, c.resolved)));
    let (ta, tb) = (fld(a, 5), fld(b, 5));
    lemma_arr(ta, tb);
    assert forall|i: int| 0 <= i < x.tys@.len() implies (x.tys@[i].id, tykind_v(x.tys@[i].kind)) == (y.tys@[i].id, tykind_v(y.tys@[i].kind)) by {
        let (ea, eb) = (items(ta)[i], items(tb)[i]);
        assert(decode_ty_row(ea, x.tys@[i]) && decode_ty_row(eb, y.tys@[i]));
        lemma_obj(ea, eb);
        lemma_tykind(fld(ea, 1), fld(eb, 1), x.tys@[i].kind, y.tys@[i].kind);
    }
    assert(x.tys@.map_values(|t: TyRow| (t.id, tykind_v(t.kind))) =~= y.tys@.map_values(|t: TyRow| (t.id, tykind_v(t.kind))));
}

// ------------------------------------------------------------------ the record's decoders, functional up to views

proof fn lemma_expns(a: Json, b: Json, x: Option<Vec<Expn>>, y: Option<Vec<Expn>>)
    requires jeq(a, b), decode_opt_expns(a, x), decode_opt_expns(b, y),
    ensures expns_v(x) == expns_v(y),
{
    if x is Some && y is Some {
        let (u, v) = (x->Some_0@, y->Some_0@);
        lemma_arr(a, b);
        assert forall|i: int| 0 <= i < u.len() implies expn_v(u[i]) == expn_v(v[i]) by {
            let (ea, eb) = (items(a)[i], items(b)[i]);
            assert(decode_expn(ea, u[i]) && decode_expn(eb, v[i]));
            lemma_obj(ea, eb);
            lemma_ostr(fld(ea, 1), fld(eb, 1), u[i].mac, v[i].mac);
            lemma_ostr(fld(ea, 2), fld(eb, 2), u[i].krate, v[i].krate);
        }
        assert(u.map_values(|e: Expn| expn_v(e)) =~= v.map_values(|e: Expn| expn_v(e)));
    }
}

proof fn lemma_mark(a: Json, b: Json, x: Mark, y: Mark)
    requires jeq(a, b), decode_mark(a, x), decode_mark(b, y),
    ensures mark_v(x) == mark_v(y),
{
    lemma_obj(a, b);
    lemma_opt_usize(fld(a, 8), fld(b, 8), x.self_adt, y.self_adt);
    lemma_expns(fld(a, 5), fld(b, 5), x.expn, y.expn);
    if x.attrs is Some && y.attrs is Some {
        let (u, v, pa, pb) = (x.attrs->Some_0@, y.attrs->Some_0@, fld(a, 6), fld(b, 6));
        lemma_arr(pa, pb);
        assert forall|i: int| 0 <= i < u.len() implies u[i]@ == v[i]@ by { lemma_str(items(pa)[i], items(pb)[i], u[i], v[i]); }
        assert(u.map_values(|w: Vec<u8>| w@) =~= v.map_values(|w: Vec<u8>| w@));
    }
    if x.cfgs is Some && y.cfgs is Some {
        let (u, v, pa, pb) = (x.cfgs->Some_0@, y.cfgs->Some_0@, fld(a, 7), fld(b, 7));
        lemma_arr(pa, pb);
        assert forall|i: int| 0 <= i < u.len() implies cfg_v(u[i]) == cfg_v(v[i]) by {
            let (ea, eb) = (items(pa)[i], items(pb)[i]);
            assert(decode_cfg(ea, u[i]) && decode_cfg(eb, v[i]));
            lemma_obj(ea, eb);
            lemma_ostr(fld(ea, 1), fld(eb, 1), u[i].pred, v[i].pred);
            lemma_expns(fld(ea, 2), fld(eb, 2), u[i].expn, v[i].expn);
            if let (Some(s1), Some(s2)) = (u[i].site, v[i].site) { lemma_obj(fld(ea, 3), fld(eb, 3)); }
        }
        assert(u.map_values(|c: CfgRec| cfg_v(c)) =~= v.map_values(|c: CfgRec| cfg_v(c)));
    }
}

proof fn lemma_mono(a: Json, b: Json, x: MonoRow, y: MonoRow)
    requires jeq(a, b), decode_mono_row(a, x), decode_mono_row(b, y),
    ensures mono_v(x) == mono_v(y),
{
    lemma_obj(a, b);
    if x.uses is Some && y.uses is Some { lemma_usizes(fld(a, 2), fld(b, 2), x.uses->Some_0@, y.uses->Some_0@); }
    if x.mentions is Some && y.mentions is Some { lemma_usizes(fld(a, 3), fld(b, 3), x.mentions->Some_0@, y.mentions->Some_0@); }
    lemma_usizes(fld(a, 4), fld(b, 4), x.raw@, y.raw@);
    lemma_usizes(fld(a, 5), fld(b, 5), x.statics@, y.statics@);
}

/// **`decode_e9` is functional up to views**, for any two `jeq` JSON values.
pub proof fn lemma_e9_func(a: Json, b: Json, x: E9Rec, y: E9Rec)
    requires jeq(a, b), decode_e9(a, x), decode_e9(b, y),
    ensures e9_v(x) == e9_v(y),
{
    lemma_obj(a, b);
    let (oa, ob) = (fld(a, 11), fld(b, 11));
    lemma_obj(oa, ob);
    let (pa, pb) = (fld(oa, 1), fld(ob, 1));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.mono@.len() implies mono_v(x.mono@[i]) == mono_v(y.mono@[i]) by {
        lemma_mono(items(pa)[i], items(pb)[i], x.mono@[i], y.mono@[i]);
    }
    assert(x.mono@.map_values(|r: MonoRow| mono_v(r)) =~= y.mono@.map_values(|r: MonoRow| mono_v(r)));
    let (pa, pb) = (fld(oa, 2), fld(ob, 2));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.statics@.len() implies static_v(x.statics@[i]) == static_v(y.statics@[i]) by {
        let (ea, eb) = (items(pa)[i], items(pb)[i]);
        assert(decode_static_row(ea, x.statics@[i]) && decode_static_row(eb, y.statics@[i]));
        lemma_obj(ea, eb);
        lemma_usizes(fld(ea, 3), fld(eb, 3), x.statics@[i].raw@, y.statics@[i].raw@);
    }
    assert(x.statics@.map_values(|r: StaticRow| static_v(r)) =~= y.statics@.map_values(|r: StaticRow| static_v(r)));
    let (pa, pb) = (fld(oa, 3), fld(ob, 3));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.asm@.len() implies asm_v(x.asm@[i]) == asm_v(y.asm@[i]) by {
        let (ea, eb) = (items(pa)[i], items(pb)[i]);
        assert(decode_asm_row(ea, x.asm@[i]) && decode_asm_row(eb, y.asm@[i]));
        lemma_obj(ea, eb);
    }
    assert(x.asm@.map_values(|r: AsmRow| asm_v(r)) =~= y.asm@.map_values(|r: AsmRow| asm_v(r)));
    let (pa, pb) = (fld(oa, 4), fld(ob, 4));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.reifies@.len() implies x.reifies@[i] == y.reifies@[i] by {
        let (ea, eb) = (items(pa)[i], items(pb)[i]);
        assert(decode_reify_row(ea, x.reifies@[i]) && decode_reify_row(eb, y.reifies@[i]));
        lemma_obj(ea, eb);
    }
    assert(x.reifies@ =~= y.reifies@);
    let (pa, pb) = (fld(oa, 5), fld(ob, 5));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.marks@.len() implies mark_v(x.marks@[i]) == mark_v(y.marks@[i]) by {
        lemma_mark(items(pa)[i], items(pb)[i], x.marks@[i], y.marks@[i]);
    }
    assert(x.marks@.map_values(|r: Mark| mark_v(r)) =~= y.marks@.map_values(|r: Mark| mark_v(r)));
    let (pa, pb) = (fld(oa, 6), fld(ob, 6));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.lex@.len() implies lex_v(x.lex@[i]) == lex_v(y.lex@[i]) by {
        let (ea, eb) = (items(pa)[i], items(pb)[i]);
        assert(decode_lex_row(ea, x.lex@[i]) && decode_lex_row(eb, y.lex@[i]));
        lemma_obj(ea, eb);
        lemma_ostr(fld(ea, 4), fld(eb, 4), x.lex@[i].group, y.lex@[i].group);
        lemma_ostr(fld(ea, 5), fld(eb, 5), x.lex@[i].mac, y.lex@[i].mac);
    }
    assert(x.lex@.map_values(|l: LexRow| lex_v(l)) =~= y.lex@.map_values(|l: LexRow| lex_v(l)));
    let (pa, pb) = (fld(oa, 7), fld(ob, 7));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.crates@.len() implies crate_row_v(x.crates@[i]) == crate_row_v(y.crates@[i]) by {
        let (ea, eb) = (items(pa)[i], items(pb)[i]);
        assert(decode_crate_row(ea, x.crates@[i]) && decode_crate_row(eb, y.crates@[i]));
        lemma_obj(ea, eb);
    }
    assert(x.crates@.map_values(|c: CrateRow| crate_row_v(c)) =~= y.crates@.map_values(|c: CrateRow| crate_row_v(c)));
    let (pa, pb) = (fld(oa, 8), fld(ob, 8));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.expns@.len() implies expn_row_v(x.expns@[i]) == expn_row_v(y.expns@[i]) by {
        let (ea, eb) = (items(pa)[i], items(pb)[i]);
        assert(decode_expn_row(ea, x.expns@[i]) && decode_expn_row(eb, y.expns@[i]));
        lemma_obj(ea, eb);
        lemma_ostr(fld(ea, 2), fld(eb, 2), x.expns@[i].mac, y.expns@[i].mac);
        lemma_ostr(fld(ea, 3), fld(eb, 3), x.expns@[i].krate, y.expns@[i].krate);
        lemma_ostr(fld(ea, 4), fld(eb, 4), x.expns@[i].mhash, y.expns@[i].mhash);
        lemma_opt_usize(fld(ea, 5), fld(eb, 5), x.expns@[i].parent, y.expns@[i].parent);
        if let (Some(s1), Some(s2)) = (x.expns@[i].site, y.expns@[i].site) { lemma_obj(fld(ea, 6), fld(eb, 6)); }
    }
    assert(x.expns@.map_values(|r: ExpnRow| expn_row_v(r)) =~= y.expns@.map_values(|r: ExpnRow| expn_row_v(r)));
    let (pa, pb) = (fld(oa, 9), fld(ob, 9));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.macros@.len() implies macro_row_v(x.macros@[i]) == macro_row_v(y.macros@[i]) by {
        let (ea, eb) = (items(pa)[i], items(pb)[i]);
        assert(decode_macro_row(ea, x.macros@[i]) && decode_macro_row(eb, y.macros@[i]));
        lemma_obj(ea, eb);
        lemma_ostr(fld(ea, 5), fld(eb, 5), x.macros@[i].body, y.macros@[i].body);
    }
    assert(x.macros@.map_values(|m: MacroRow| macro_row_v(m)) =~= y.macros@.map_values(|m: MacroRow| macro_row_v(m)));
    let (pa, pb) = (fld(oa, 10), fld(ob, 10));
    lemma_arr(pa, pb);
    assert forall|i: int| 0 <= i < x.args@.len() implies x.args@[i]@ == y.args@[i]@ by { lemma_str(items(pa)[i], items(pb)[i], x.args@[i], y.args@[i]); }
    assert(x.args@.map_values(|a: Vec<u8>| a@) =~= y.args@.map_values(|a: Vec<u8>| a@));
}

} // verus!
