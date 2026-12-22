//! `ef_val` on constants: what the operations accept, and that they fold. That what they accept is right is proved.
use x86::ef_val::{number, overlay, pointer, split, Ck, CK, PK};
use x86::tv_term::{as_const, konst, Arena};

#[test]
fn chunks() {
    let mut a = Arena { ns: vec![] };
    let t = konst(&mut a, 0x8877_6655_4433_2211);
    let u = konst(&mut a, 0xbbaa);
    let v = vec![Ck { n: 8, k: CK::Int(t) }, Ck { n: 8, k: CK::Word(t) }];
    let c = overlay(&mut a, &v, 3, &vec![Ck { n: 2, k: CK::Int(u) }], 2).unwrap();
    assert_eq!(c.iter().map(|c| c.n).collect::<Vec<_>>(), [3, 2, 3, 8]);
    let (x, y) = split(&mut a, &c, 0, 8).unwrap();
    let r = number(&mut a, &x, 8).unwrap();
    assert_eq!(as_const(&a, r), Some(0x8877_66bb_aa33_2211));
    assert!(pointer(&a, &y) == Some(PK::Word(t)));
    let (_, z) = split(&mut a, &c, 0, 4).unwrap();
    let (z, _) = split(&mut a, &z, 0, 2).unwrap();
    let r = number(&mut a, &z, 2).unwrap();
    assert_eq!(as_const(&a, r), Some(0x66bb));
    // a word that may be a pointer has no parts and is no number; past the end is nothing
    assert!(split(&mut a, &c, 0, 12).is_none());
    assert!(number(&mut a, &y, 8).is_none());
    assert!(split(&mut a, &c, 0, 17).is_none());
    // a pointer to a private object is no word
    let own = vec![Ck { n: 8, k: CK::Own { ob: 2, off: t } }];
    assert!(pointer(&a, &own) == Some(PK::Own { ob: 2, off: t }));
    assert!(number(&mut a, &own, 8).is_none());
}
