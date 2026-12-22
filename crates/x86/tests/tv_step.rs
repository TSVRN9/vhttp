//! `sym_step` over `varint_len` as shipped (vhttp's release binary at 0xd1500): no instruction is refused.
use x86::decode::decode;
use x86::tv_step::sym_step;
use x86::tv_sym::{MS, SFl};
use x86::tv_term::{Arena, Node};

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

#[test]
fn steps_varint_len() {
    let mut a = Arena { ns: (0..20).map(Node::Var).collect() };
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3; // rsp is `V_RSP`
    let mut m = MS { g, fl, stk: Vec::new(), pc: 0xd1500 };
    let (mut at, mut steps) = (0, 0);
    let mut refused = Vec::new();
    while at < VARINT_LEN.len() {
        let (i, l) = decode(&VARINT_LEN[at..], 0xd1500 + at as u64).expect("decodes");
        m.pc = 0xd1500 + at as u64;
        if sym_step(&mut a, 64, &vec![], &vec![], &mut m, &i, l as u64).is_none() {
            refused.push(0xd1500 + at as u64);
        }
        at += l;
        steps += 1;
    }
    println!("refused: {refused:x?}");
    assert_eq!((steps, refused), (11, Vec::new()));
}
