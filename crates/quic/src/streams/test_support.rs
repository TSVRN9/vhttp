use super::*;

verus! {

impl Streams {
    /// Test support: the nodes in stream `id`'s sending part's teardown slot (D10 (e)).
    #[doc(hidden)]
    pub fn send_td_len(&self, id: u64) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            match self.tx_part(id) {
                Some(p) => r matches Some(n) && n == p.td_nodes(),
                None => r is None,
            },
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        match self.find(id) {
            Some(i) => {
                proof {
                    lemma_part_at(*self, i as int);
                    assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
                }
                match &self.entries[i].send {
                    Some(p) => Some(p.td_len()),
                    None => None,
                }
            },
            None => None,
        }
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl Streams {
    /// Test support: the send queues' allocated capacity (`SendStream::buf_capacity`), summed.
    #[doc(hidden)]
    pub fn send_capacity(&self) -> usize {
        self.entries.iter().filter_map(|e| e.send.as_ref()).map(SendStream::buf_capacity).sum()
    }

    /// Test support: stream `id`'s sending part's acked, lost and in-flight counts.
    #[doc(hidden)]
    pub fn send_range_counts(&self, id: u64) -> Option<(usize, usize, usize)> {
        for e in &self.entries {
            if e.id == id {
                return e.send.as_ref().map(SendStream::range_counts);
            }
        }
        None
    }

    /// Test support: stream `id`'s sending part's bytes buffered, the window its range bound is in (D10 (d)).
    #[doc(hidden)]
    pub fn send_buffered(&self, id: u64) -> Option<usize> {
        for e in &self.entries {
            if e.id == id {
                return e.send.as_ref().map(SendStream::buffered);
            }
        }
        None
    }
}
