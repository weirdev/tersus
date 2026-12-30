# Worker lifetime

The Linux x86-64 supervisor uses `/usr/bin/setsid` and `/bin/bash` (4.1 or newer)
for each lane. Bash starts a pipe reader in the private group, then replaces
itself with the worker. The supervisor owns the only writer. If it dies, even
by SIGKILL, the reader sees EOF and kills its own group. During normal cleanup
`waitid(WNOWAIT)` leaves the leader unreaped until the group has been signalled.

The public CLI holds the write end of a second pipe while waiting for `run`.
`run` passes the read end through stdin to the supervisor. The private
`--cli-pipe` argument tells the supervisor to check it before discovery and
while launching and polling lanes. If the CLI dies, the supervisor cancels and
reaps every active lane instead of retrying cases or saving failure history.
Direct driver calls omit this argument and may use ordinary stdin.

Tests must stay in the worker's group. A test that starts a new session or moves
to another process group escapes this cleanup. `alloc_attribution.py` keeps its
standalone session only outside a supervised integration lane. Its own 180 s
limit stops the lane if it fires before the supervisor deadline; the supervisor
reports a signal and resumes at the next case.

The case clock restarts only after the status, elapsed time, byte count, next
planned ID and all diagnostic bytes are present. Even without a deadline, a
crash uses time since the last complete frame, not time since the lane started.
The supervisor reads just the header and ID while polling; reconciliation
uses `testrun::workers::framing::readRecord` on the full stream.
