//! A transaction as a function that is run again when it must be: `Session::transact` and `Db::transact`. By hand that is a loop around BEGIN and COMMIT with a decision for each error, and
//! every one of them can be got wrong: to go on after an error that ended the transaction, to leave it open on an early return, to try for ever what never fits, or to run again after `Io` what may be on the drive.
use db_query::exec::Out;
use db_query::sem::SqlErr;
use db_query::val::Value;
use dbkv::session::Fail;
use dbkv::stmt::{read, Kind};
use dbspec::seams::DbError;
use std::time::{Duration, SystemTime};

/// What `transact` needs of a session.
pub(crate) trait Runs {
    fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail>;
    fn is_idle(&self) -> bool;
    /// The database was opened again, perhaps with a longer file, since the last call here.
    fn behind(&self) -> bool;
}

/// A transaction that `transact` has begun and will end.
pub struct Tx<'a> {
    on: &'a mut dyn Runs,
    /// The error that ended it, and whether another try may go better.
    over: Option<(Fail, bool)>,
    /// COMMIT or ROLLBACK was sent.
    ended: bool,
    tries: u32,
}

impl Tx<'_> {
    /// One statement, as `Session::run` runs it. An error of SQL (`Fail::Sql`) changes nothing, and the transaction goes on if this is not passed on. After any other error it is gone, whatever the function returns then.
    /// BEGIN, COMMIT and ROLLBACK are errors of SQL here (`TxnControl`): return an `Err` to roll back.
    pub fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        if self.over.is_some() {
            return Err(Fail::RolledBack);
        }
        if !matches!(read(sql).0, Kind::Other) {
            return Err(Fail::Sql(SqlErr::TxnControl));
        }
        let r = self.on.run(sql, params);
        self.note(&r);
        r
    }

    /// 1 the first time, and one more each time the function is run again. Who does not want to try for ever returns an `Err` when it is too much.
    pub fn tries(&self) -> u32 {
        self.tries
    }

    fn note(&mut self, r: &Result<Out, Fail>) {
        self.over = match r {
            Ok(_) | Err(Fail::Sql(_)) => return,
            // `Full`: again only if there is more room now. `RolledBack`: nothing here failed before, so the database was opened again
            Err(Fail::Store(DbError::Full)) => Some((Fail::Store(DbError::Full), self.on.behind())),
            Err(Fail::Store(e)) => Some((Fail::Store(*e), matches!(e, DbError::Conflict))),
            Err(Fail::RolledBack) => Some((Fail::RolledBack, true)),
            Err(Fail::Limit) => Some((Fail::Limit, false)),
            Err(Fail::Closed) => Some((Fail::Closed, false)),
            Err(Fail::NoConn) => Some((Fail::NoConn, false)),
        };
    }

    /// Leaves the session without a transaction. An `Err` is news of earlier transactions, not of this one: the database failed.
    fn give_up(&mut self) -> Result<(), Fail> {
        self.ended = true;
        if self.on.is_idle() {
            return Ok(());
        }
        match self.on.run(b"ROLLBACK", &vec![]) {
            Err(e @ (Fail::Closed | Fail::Store(_))) => Err(e),
            _ => Ok(()),
        }
    }
}

impl Drop for Tx<'_> {
    /// The function panicked.
    fn drop(&mut self) {
        if !self.ended {
            let _ = self.give_up();
        }
    }
}

pub(crate) fn transact<T, E: From<Fail>>(on: &mut dyn Runs, mut f: impl FnMut(&mut Tx) -> Result<T, E>) -> Result<T, E> {
    if !on.is_idle() {
        // the transaction that is open is somebody's
        return Err(Fail::Sql(SqlErr::TxnControl).into());
    }
    let mut tries = 0u32;
    loop {
        tries = tries.saturating_add(1);
        match on.run(b"BEGIN", &vec![]) {
            Ok(_) => {}
            // the database was opened again just then
            Err(Fail::RolledBack) if on.is_idle() => continue,
            Err(e) => return Err(e.into()),
        }
        let mut t = Tx { on: &mut *on, over: None, ended: false, tries };
        let r = f(&mut t);
        if t.over.is_none() {
            match r {
                Err(e) => {
                    t.give_up()?;
                    return Err(e);
                }
                Ok(x) => {
                    t.ended = true;
                    let c = t.on.run(b"COMMIT", &vec![]);
                    t.note(&c);
                    if t.over.is_none() {
                        c?;
                        return Ok(x);
                    }
                    t.give_up()?;
                }
            }
        } else {
            t.give_up()?;
            if let (Some((_, false)), Err(e)) = (&t.over, r) {
                return Err(e);
            }
        }
        match t.over.take() {
            Some((why, true)) => {
                if matches!(why, Fail::Store(DbError::Conflict)) {
                    rest(tries);
                }
            }
            Some((why, false)) => return Err(why.into()),
            None => unreachable!(),
        }
    }
}

/// Who lost a few times in a row waits a little, each time longer and not all the same, so that somebody gets through.
pub(crate) fn rest(tries: u32) {
    if tries > 2 {
        let most = 50u64 << tries.min(9);
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.subsec_nanos() as u64);
        std::thread::sleep(Duration::from_micros(most / 2 + now / 100 % (most / 2)));
    }
}
