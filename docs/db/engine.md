# The engine: what is left, by `phase-db-engine`

Judged as someone choosing a database would. In this order; each line is true when it says *done*.

| what | state |
|---|---|
| reads of many threads at once (`kvdb/threads.md`, "Reads side by side") | *done* |
| reads while a commit flushes: the device is lent out of the database for the flush, the rest answers from memory | next |
| online backup, compaction | in work (`eng-backup`) |
| recovery bounded by the log, corruption named by block, an online check | in work (`eng-recovery`) |
| one flush a commit without a new premise (below) | designed, not begun |
| what a reader of `README.md` could believe that `dbkv::db::theorem` does not say | last |

## One flush a commit, on the premises there are

`disk/design.md` says that one flush needs trust in checksums. It does not, if a byte can say by itself that it is new: write 7 bits in each byte and let the eighth be the
turn, which changes each time a place in the log is written again. After a crash each byte is old or new (premise 2), so a record is whole exactly if every byte has the new turn. Price: 8/7 of the
bytes; a place must be known to hold the old turn before it is written, so what lies behind the log's end after a crash is cleaned ahead. Damage of 4 bytes (premise 4) can look like a tear: the
checksum gives back up to 4 lost bytes at a known place, so it is told apart. And a drive that loses a write of the last commit and says nothing is no longer noticed, which the mirrors do today.
