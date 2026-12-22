//! The segment checker over a shipped function: `varint_len`'s bytes (vhttp's release binary at 0xd1500) against its MIR, and the
//! same bytes with one constant, condition or register changed, each refused.
//! `TV_MIR_DUMP=<mir-wire.json> cargo test -p x86 --test tv_check -- --nocapture`; skipped when unset.
use ctmir::eval_tab::{t_inst_body, tabs, Tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::{parse_manifests, Policy};
use ctmir::schema::decode;
use x86::tv_cut::Cut;
use x86::tv_leak::{pt_pub_x, PT, XT};
use x86::tv_mir::sym_entry;
use x86::tv_mt::{mt, Mx};
use x86::tv_mx::{Cx, RK};
use x86::tv_seg::segment;
use x86::tv_sym::{MS, SFl, SV};
use x86::tv_term::{Arena, Node};

const SYM: u64 = 0xd1500;
const VARINT_LEN: [u8; 46] = [
    0xb8, 0x01, 0x00, 0x00, 0x00, // mov $0x1,%eax
    0x48, 0x83, 0xff, 0x40, // cmp $0x40,%rdi
    0x72, 0x22, // jb
    0xb8, 0x02, 0x00, 0x00, 0x00, // mov $0x2,%eax
    0x48, 0x81, 0xff, 0x00, 0x40, 0x00, 0x00, // cmp $0x4000,%rdi
    0x72, 0x14, // jb
    0x31, 0xc0, // xor %eax,%eax
    0x48, 0x81, 0xff, 0x00, 0x00, 0x00, 0x40, // cmp $0x40000000,%rdi
    0x0f, 0x93, 0xc0, // setae %al
    0x48, 0x8d, 0x04, 0x85, 0x04, 0x00, 0x00, 0x00, // lea 0x4(,%rax,4),%rax
    0xc3, // ret
];

struct In { m: MirCrate, tb: Tabs, pol: Policy }

fn load() -> Option<In> {
    let bytes = std::fs::read(std::env::var("TV_MIR_DUMP").ok()?).ok()?;
    let man = std::env::var("TV_MIR_MANIFEST").unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt").into());
    let m = decode(parse(&bytes).expect("parse")).expect("decode");
    let tb = tabs(&m).expect("tabs");
    let pol = parse_manifests(&vec![std::fs::read(man).expect("manifest")]).ok().expect("policy");
    Some(In { m, tb, pol })
}

fn cut0(x: &In, i: usize) -> Cut {
    let mut a = Arena { ns: (0..20).map(Node::Var).collect() };
    let f = sym_entry(&x.m, &x.tb, i, &mut a, vec![SV::Int(4 + 7)]).expect("sym_entry");
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc: SYM };
    Cut { a, m, f, bb: 0, facts: vec![], src: vec![], fl: (0..20).map(|k| k < 4).collect() }
}

fn check(x: &In, i: usize, code: &[u8]) -> Option<(Arena, PT)> {
    let mut code = code.to_vec();
    code.extend([0xcc; 15]);
    let cx = Cx { code, sym: SYM, stk: 64, rk: RK { n: 8, max: u64::MAX, slots: 1 } };
    let mx = Mx { m: &x.m, tb: &x.tb, pol: &x.pol };
    let b = t_inst_body(&x.m, &x.tb, i).expect("body");
    segment(&mx, b, &cx, &vec![cut0(x, i)], 0)
}

fn leaves(t: &PT) -> usize {
    fn x(t: &XT) -> usize { match t { XT::Lk(_, w) => x(w), XT::If(_, a, b) => x(a) + x(b), _ => 1 } }
    match t { PT::Ev(_, w) => leaves(w), PT::If(_, a, b) => leaves(a) + leaves(b), PT::X(w) => x(w), PT::Dead => 0 }
}

#[test]
fn varint_len_checks() {
    let Some(x) = load() else { return };
    let i = x.m.insts.iter().position(|x| x.name == b"wire::varint::varint_len").expect("varint_len");
    {
        let c = cut0(&x, i);
        let (mut a, mut facts) = (c.a, vec![]);
        let mx = Mx { m: &x.m, tb: &x.tb, pol: &x.pol };
        let t = mt(&mx, t_inst_body(&x.m, &x.tb, i).unwrap(), &vec![0], &mut a, &mut facts, c.f, 0, true, 400);
        println!("MIR side: {}", t.is_some());
    }
    let (a, t) = check(&x, i, &VARINT_LEN).expect("varint_len is refused");
    let fl: Vec<bool> = (0..20).map(|k| k < 4).collect();
    let pb = pt_pub_x(&a, &vec![fl.clone()], &fl, &mut vec![], false, &t);
    println!("accepted: {} leaves, {} terms, leakage a function of the MIR trace: {pb}", leaves(&t), a.ns.len());
    assert!(pb);
    // (offset, new byte): a result, a bound, a condition, a register, an addend
    for (o, v) in [(1, 2), (8, 0x41), (9, 0x76), (8 - 1, 0xfe), (19, 0x41), (32, 0x41), (34, 0x92), (41, 5), (12, 3)] {
        let mut c = VARINT_LEN;
        assert_ne!(c[o], v);
        c[o] = v;
        assert!(check(&x, i, &c).is_none(), "changed byte {o} is accepted");
    }
}
