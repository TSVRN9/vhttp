//! `check_exits` on hand-made code, and on the executable segments of `TV_OS` when it is set.
use x86::tv_exit::check_exits;

fn pad(mut v: Vec<u8>) -> Vec<u8> { v.extend([0xcc; 15]); v }

#[test]
fn finds_a_syscall_without_ud2() {
    // mov $231,%eax; syscall; ud2
    assert!(check_exits(&pad(vec![0xb8, 231, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b])).is_empty());
    // syscall; ret
    assert_eq!(check_exits(&pad(vec![0x0f, 0x05, 0xc3])), vec![0]);
    // inside another instruction: mov $0x050f, %eax
    assert_eq!(check_exits(&pad(vec![0xb8, 0x0f, 0x05, 0, 0])), vec![1]);
}

#[test]
fn shipped() {
    let Ok(p) = std::env::var("TV_OS") else { return };
    let img = x86::elf::read_elf(&std::fs::read(p).unwrap()).expect("elf");
    for g in img.segs.iter().filter(|g| g.x) {
        let at: Vec<String> = check_exits(&g.data).iter().map(|o| format!("{:#x}", g.vaddr + *o as u64)).collect();
        println!("SYSCALL without UD2, any byte offset: {at:?}");
    }
}
