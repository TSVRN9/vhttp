//! The input-cost gate's fixture shell: `run`'s loop calls `on_datagram` and `on_wake`.
#![allow(dead_code)] // fields the demos use
use fx_lib::budget::Budget;
use fx_lib::{budgeted, CapVec, Item, Marked, Node, Other, Tracked};
use std::marker::PhantomData;
use std::net::UdpSocket;

type Rng = fn(&mut [u8]);

fn zero(b: &mut [u8]) {
    let _ = b;
}

pub struct Server {
    log: CapVec<u8>,
    v: Vec<u8>,
    other: Other,
    items: Vec<Item>,
    lines: Vec<Vec<u8>>,
    tree: Option<Box<Node>>,
    rng: Rng,
    n: u64,
}

impl Server {
    pub fn new() -> Server {
        let other = Other { v: Vec::new() };
        Server { log: CapVec::with_capacity(64), v: Vec::new(), other, items: Vec::new(), lines: Vec::new(), tree: None, rng: zero, n: 0 }
    }

    pub fn on_datagram(&mut self, d: &[u8]) {
        self.log.push(d.len() as u8);
        let mut bud = Budget::mint(d.len() as u64 + 1);
        self.n += budgeted::sum_w(d, Tracked::new(&mut bud));
        budgeted::reset_w(&mut self.lines, Tracked::new(&mut bud));
        let m = Marked { v: Vec::new(), g: PhantomData };
        self.n += m.v.len() as u64;
        std::mem::forget(self.churn());
        fx_vendor::tick(&mut self.v, d.len() as u8);
    }

    pub fn on_wake(&mut self, now: u64) {
        self.n = now;
        self.v.push(1);
        while self.v.len() > 8 {
            self.v.pop();
        }
    }

    /// Takes the tree out across a call that can unwind: its drop is on the cleanup path only.
    fn churn(&mut self) -> Option<Box<Node>> {
        let t = self.tree.take();
        self.check();
        std::mem::replace(&mut self.tree, t)
    }

    fn check(&self) {
        assert!(self.n < u64::MAX);
    }
}

/// Startup only: its push is not on the input path.
pub fn load_config(d: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    v.push(d.len() as u8);
    v
}

pub fn run(sock: UdpSocket) -> std::io::Result<()> {
    let mut srv = Server::new();
    let mut buf = [0u8; 1500];
    loop {
        let (n, _) = sock.recv_from(&mut buf)?;
        srv.on_datagram(&buf[..n]);
        srv.on_wake(0);
    }
}
