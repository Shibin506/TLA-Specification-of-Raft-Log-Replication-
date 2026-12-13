# Checking your own Raft implementation against this model

This guide is for anyone who has written a Raft (or Raft-like) system, for example as a
distributed-systems course project, and wants to use this spec to find safety and liveness
bugs in it before anyone else does.

The spec does not read your code. What it gives you is a precise reference: every rule your
implementation follows can be compared with an action in `spec/Raft.tla`, and any rule you
changed can be changed in the spec too, so TLC tells you whether your variant is still safe.

## 1. Map your handlers to the spec's actions

| Your code (typical name) | Spec action | What to compare |
|---|---|---|
| election timer fires | `Timeout(i)` | term +1, become candidate, vote for self, reset the vote count |
| `RequestVote` handler | `RequestVote(i, j)` | one vote per term; the log up-to-date check (`UpToDate`); the term update |
| vote counting | `BecomeLeader(i)` | strict majority; reset of `matchIndex` |
| client `Put` on the leader | `ClientRequest(i, k, v)` | append to the leader's own log only |
| `AppendEntries` handler | `AppendEntries(i, j, prev)` | the consistency check at `prev`; truncating **only on conflict**; `commitIndex = min(leaderCommit, last new index)` |
| leader's commit loop | `AdvanceCommitIndex(i)` | majority of `matchIndex`; **only entries from the current term** |
| any message with a higher term | `UpdateTerm(i, j)` | step down, clear `votedFor` |

Read each action next to your handler. Most bugs show up at this step, before running anything.

## 2. Encode your variant and let TLC check it

The common deviations seen in course projects, and where to make them in the spec:

- **Committing entries from earlier terms by counting replicas.** This is already a switch:
  set `BuggyCommit = TRUE` (see `models/raft3_buggy.cfg`). TLC returns a 22-step trace in a few
  seconds.
- **Truncating the follower's log on every AppendEntries** (instead of only on a conflict).
  In `AppendEntries`, replace `newLog` with `Append(SubSeq(log[j], 1, prev), log[i][last])`
  in every case, and run `raft3`. Watch `LogMatching` and `StateMachineSafety`.
- **Skipping the log up-to-date check in RequestVote.** Delete the `UpToDate(i, j)` line and
  run `raft3`. Watch `LeaderCompleteness`.
- **Not clearing `votedFor` when the term changes.** In `UpdateTerm`, keep `votedFor`
  unchanged instead of resetting it, and run `live3`: candidates can be refused votes they
  should get.
- **Counting the vote of a server that is in a later term.** Drop the
  `currentTerm[j] <= currentTerm[i]` guard from `RequestVote`. Watch `ElectionSafety`.
- **Majority computed as `n / 2` instead of `n / 2 + 1`.** Change `Quorum` to
  `2 * Cardinality(Q) >= Cardinality(Server)` and run a 4-server model (copy `raft3.cfg`, add
  `s4`). Watch `ElectionSafety`.

To check a change, copy a config, change the constants, and run it:

```bash
cp models/raft3.cfg models/mine.cfg   # edit Server, MaxTerm, MaxLogLen, BuggyCommit...
scripts/tlc.sh mine
```

## 3. Turn a counterexample into a test

When TLC finds a violation, dump the trace and print it as a table:

```bash
scripts/tlc.sh mine -dumpTrace json mine.json
python3 scripts/trace_table.py mine.json
```

Each row is one step (`Timeout(s1)`, `RequestVote(s1, s3)`, `AppendEntries(s2, s1, 0)`...).
Replay those steps as a deterministic test against your implementation: deliver exactly
those messages, in that order, with timers controlled by the test. If your system reaches the
same bad state, you have a reproducible bug. If it does not, find which rule differs between
your code and the spec, because one of the two is wrong.

## 4. Choosing bounds

| Bound | Small (seconds) | Default (under a minute) | Bigger (minutes to hours) |
|---|---|---|---|
| servers | 3 | 3 | 5 |
| `MaxTerm` | 2 | 3 | 4 |
| `MaxLogLen` | 1 | 2 | 3 |
| `Val` | `{v1}` | `{v1, v2}` | `{v1, v2}` |

Most Raft bugs need two or three terms and one or two entries, so the default bounds catch
them. Keep `SYMMETRY ServerSymmetry` for safety runs (about 6x fewer states with 3 servers).
Remove it for liveness runs and for the refinement check, where it is unsound.

## 5. What this model will not catch

- **Message-level bugs.** RPCs are atomic here, so bugs that need a lost, duplicated or
  reordered message are out of scope. One example is acting on a reply that arrives after the
  term changed. Guard every reply handler with a term check in your code.
- **Persistence bugs.** Not writing `currentTerm`, `votedFor` or the log to disk before
  replying is outside the model.
- **Membership changes, snapshots and log compaction.**
- **Performance.** TLC checks what can happen, not how fast.
