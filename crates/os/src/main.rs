//! The shipped binary: `shell::host::program` over the system calls. Its result is the exit code.
fn main() {
    std::process::exit(shell::host::program(os::Os).0)
}
