//! The shipped binary (CUTOVER, design §7.1): `start` boots the verified `Server` over the shipped units, then
//! `Server::run` turns it forever. Everything past `start` is verified code.
use shell::server::Server;
use shell::units_g::qsg_needs::ShippedUnits;

fn main() {
    let mut cfg = None;
    match os::start::<ShippedUnits<'_>>(&mut cfg) {
        Ok((s, mut io)) => Server::run(s, &mut io),
        Err(e) => {
            eprintln!("server: {e}");
            std::process::exit(1)
        },
    }
}
