# TLA+ Specification of Raft Log Replication

A TLA+ specification of Raft leader election and log replication. The TLC model checker
checks it on 3- and 5-server models. It includes:

- **Safety:** Election Safety, Log Matching, Leader Append-Only, Leader Completeness and State
  Machine Safety, all checked as invariants or action properties.
- **Liveness:** a leader is eventually elected, and re-elected after every leader failure,
  under explicitly stated fairness assumptions. Without those assumptions the property fails.
- **Refinement:** Raft implements a plain, single-copy key-value store spec, checked by TLC
  through a refinement mapping.
- **A reproduced bug:** the broken commit rule from Figure 8 of the Raft paper. TLC finds the
  counterexample in seconds.
- **Docs for newcomers:** each property is explained in plain words, with diagrams. A
  separate guide shows how to check your own Raft project against the model.

```
spec/
  Raft.tla            the protocol: state, actions, safety and liveness properties
  KVStore.tla         the abstract key-value store (one log, never rolled back)
  RaftKV.tla          refinement mapping Raft -> KVStore
models/
  MC.tla              model-checking harness (symmetry)
  raft3.cfg           3 servers, safety                       (should pass)
  raft5.cfg           5 servers, safety                       (should pass)
  raft3_refinement.cfg  3 servers, Raft refines KVStore       (should pass)
  live3.cfg           3 servers, leader liveness              (should pass)
  live5.cfg           5 servers, leader liveness              (should pass)
  raft3_buggy.cfg     broken commit rule                      (should FAIL: StateMachineSafety)
  live3_naive.cfg     no randomized-timeout assumption        (should FAIL: EventuallyLeader)
scripts/
  get-tlc.sh          download tla2tools.jar into tools/
  tlc.sh              run TLC on one model
  check-all.sh        run every model and check each ends as expected
  trace_table.py      print a TLC counterexample as a Markdown table
docs/
  using-this-model.md checking your own Raft implementation with this spec
```

## Quick start

You need Java 11 or newer.

```bash
scripts/get-tlc.sh
```

```bash
scripts/tlc.sh raft3
```

```bash
scripts/check-all.sh
```

`scripts/tlc.sh <model>` runs one model. `scripts/check-all.sh` runs all seven: it expects the
five correct models to pass and the two deliberately broken ones to fail, and it exits
non-zero if any model ends differently. CI runs the same script on every push.

To look at a counterexample step by step:

```bash
scripts/tlc.sh raft3_buggy -dumpTrace json trace.json
```

```bash
python3 scripts/trace_table.py trace.json
```

## Results

Run with TLC 1.8.0 on 4 cores.

| Model | Servers | Bounds | Checks | Result |
|---|---|---|---|---|
| `raft3` | 3 | 3 terms, 2 entries, 2 values | all safety properties | ✅ no violation: 1,577,664 distinct states, depth 25, 33 s |
| `raft3_buggy` | 3 | 4 terms, 1 entry | StateMachineSafety, broken commit rule | ❌ violated as expected: 22-step trace (below), found in 7 s |
| `raft5` | 5 | 2 terms, 1 entry, 1 value | all safety properties | ✅ no violation: 367,262 distinct states, depth 26, 78 s |
| `raft3_refinement` | 3 | 3 terms, 2 entries, 2 values | Raft refines KVStore | ✅ refinement holds: 9,462,451 distinct states (no symmetry), 15 min |
| `live3` | 3 | 3 terms, 1 entry | EventuallyLeader, LeaderRecovery | ✅ both hold: 150,352 distinct states, 11 s |
| `live5` | 5 | 2 terms, elections only | EventuallyLeader, LeaderRecovery | ✅ both hold: 115,396 distinct states, 48 s |
| `live3_naive` | 3 | 2 terms | EventuallyLeader without the timeout assumption | ❌ violated as expected: split votes until the terms run out (below), 1 s |

`live5` checks elections only (no client entries). Logs affect liveness only through the
vote rule, which `live3` covers, and with entries the 5-server state space grows past 10
million states before the liveness check even starts.

"Bounds" are the model's limits: `MaxTerm`, `MaxLogLen` and the set of client values. A
model check covers every reachable state within those limits, not every possible run of a
real cluster. See [What the model leaves out](#what-the-model-leaves-out).

---

## New to TLA+? Read this first

TLA+ describes a system as a **state machine**:

- **Variables** hold the whole state. Here they are each server's term, role, vote and log,
  and so on.
- **`Init`** says what the starting states are.
- **Actions** are formulas relating the current state to the next one. In
  `currentTerm' = [currentTerm EXCEPT ![i] = @ + 1]`, the primed variable means "in the next
  state". `Next` is the disjunction of all actions: each step of the system is one action
  happening.
- An **invariant** is a formula that must hold in every reachable state.
- A **temporal property** is a statement about whole behaviors, such as "eventually there is a
  leader".

**TLC** explores every state reachable from `Init` by `Next`, within the bounds a model sets,
and checks the invariants in each one. When one fails, it prints the shortest sequence of
steps that reaches the bad state. That is what makes it useful for protocols like Raft, where
bugs hide in rare interleavings that tests seldom hit.

Some notation used below:

| TLA+ | Meaning |
|---|---|
| `/\`, `\/`, `~`, `=>` | and, or, not, implies |
| `\A x \in S : P` / `\E x \in S : P` | for all / there exists |
| `[f EXCEPT ![x] = v]` | the function `f` with `f[x]` changed to `v` |
| `<< a, b >>`, `Len(s)`, `SubSeq(s, m, n)`, `Append(s, e)` | sequences (logs are sequences of entries) |
| `[][A]_vars` | every step is an `A` step or leaves `vars` unchanged |
| `<>P`, `[]<>P` | eventually `P`; `P` holds again and again forever |
| `WF_vars(A)` | weak fairness: if `A` stays possible, it eventually happens |

## The model

### State

Each server `s` has:

| Variable | Meaning |
|---|---|
| `currentTerm[s]` | the latest term `s` has seen |
| `state[s]` | `Follower`, `Candidate` or `Leader` |
| `votedFor[s]` | who `s` voted for in its current term (or `Nil`) |
| `log[s]` | a sequence of entries `[term, key, val]`, each a client `Put(key, val)` |
| `commitIndex[s]` | the highest log index `s` knows is committed |
| `votesGranted[s]` | when `s` is a candidate: who has voted for it this term |
| `matchIndex[l][s]` | when `l` is leader: the highest index `l` knows `s` holds |

Two **ghost variables** record history. They are not part of Raft, but they make the
properties easy to state:

- `elected`: the set of `<<term, server>>` pairs, one for each election won;
- `committed`: every entry a leader committed, with its index and the term of the leader that
  committed it.

### Actions

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Follower
    Follower --> Candidate: Timeout
    Candidate --> Candidate: Timeout (split vote, new term)
    Candidate --> Leader: BecomeLeader (votes from a majority)
    Candidate --> Follower: UpdateTerm / AppendEntries from the current leader
    Leader --> Follower: UpdateTerm (sees a higher term)
```

| Action | What happens |
|---|---|
| `Timeout(i)` | `i`'s election timer fires. It moves to the next term, becomes a candidate and votes for itself. |
| `RequestVote(i, j)` | Candidate `i` asks `j` for a vote and `j` grants it. Allowed only if `j` hasn't voted for anyone else this term and `i`'s log is at least as up to date as `j`'s. |
| `BecomeLeader(i)` | Candidate `i` has votes from a majority and becomes leader. |
| `ClientRequest(i, k, v)` | Leader `i` appends `Put(k, v)` to its own log. |
| `AppendEntries(i, j, prev)` | Leader `i` sends `j` at most one entry after index `prev`. `j` accepts if its entry at `prev` has the same term as the leader's. It then drops any conflicting suffix, appends the entry, and advances its `commitIndex`. |
| `AdvanceCommitIndex(i)` | Leader `i` commits up to index `n` once a majority holds entry `n`. This applies **only if entry `n` is from `i`'s current term**. |
| `UpdateTerm(i, j)` | `i` learns that `j` is in a higher term (every RPC carries the term), steps down and clears its vote. |

### Modeling choices

- **Atomic RPCs.** A request and its reply happen in one step. This keeps the state space
  small enough to check 5-server models. The cost is that lost, duplicated and reordered
  messages aren't modeled. A dropped request is simply a step that never happens, which the
  model already allows.
- **`nextIndex` is not tracked.** `AppendEntries` may use any `prev` whose consistency check
  passes. That covers every value `nextIndex` could take, so the model allows everything the
  real protocol allows, and safety results carry over.
- **Timeouts at any moment** in the safety spec. Any non-leader may start an election at any
  time, which stands in for crashes, partitions and slow networks as far as safety is
  concerned.

## Safety properties

All five are checked by `raft3` and `raft5`.

### Election Safety: at most one leader per term

```tla
ElectionSafety == \A e1, e2 \in elected : e1[1] = e2[1] => e1[2] = e2[2]
```

Two servers can't both win term `t`. Each server votes at most once per term, and any two
majorities share at least one server.

```mermaid
flowchart LR
    subgraph "term 5, 5 servers"
    A[s1 votes A] --- B[s2 votes A] --- C[s3 votes A or B?]
    D[s4 votes B] --- E[s5 votes B]
    end
    C -. "only one vote per term,<br/>so A and B can't both reach 3" .-> X((at most one leader))
```

### Log Matching: same index and term means same prefix

```tla
LogMatching ==
    \A i, j \in Server : \A n \in 1..Min(Len(log[i]), Len(log[j])) :
        log[i][n].term = log[j][n].term => SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)
```

A leader creates at most one entry per index in its term. A follower accepts an entry only
if its previous entry matches the leader's (the consistency check). By induction, matching
entries mean matching histories.

```
index      1    2    3    4
s1       [1:a][1:b][3:c][3:d]
s2       [1:a][1:b][3:c]          <- entry 3 has term 3 in both, so entries 1..3 are equal
s3       [1:a][2:x]               <- entry 2 differs in term: no claim about it
```

### Leader Append-Only: leaders never rewrite their own logs

```tla
LeaderAppendOnly ==
    [][\A i \in Server : (state[i] = Leader /\ state'[i] = Leader) => IsPrefix(log[i], log'[i])]_vars
```

This is an action property: it is about pairs of consecutive states.

### Leader Completeness: committed entries survive leader changes

```tla
LeaderCompleteness ==
    \A c \in committed : \A i \in Server :
        (state[i] = Leader /\ currentTerm[i] > c.term) =>
            c.index <= Len(log[i]) /\ log[i][c.index] = c.entry
```

Every leader of a later term already has every committed entry. This is why Raft never has
to move entries from followers back to a leader. It depends on two rules working together:

1. **The vote restriction:** a server only votes for a candidate whose log is at least as up
   to date as its own.
2. **The commit rule:** a leader counts replicas only for entries from its own term.

### State Machine Safety: everyone applies the same commands in the same order

```tla
StateMachineSafety ==
    /\ \A c, d \in committed : c.index = d.index => c.entry = d.entry
    /\ \A i \in Server : commitIndex[i] <= Len(log[i])
    /\ \A i, j \in Server : \A n \in 1..Min(commitIndex[i], commitIndex[j]) :
           log[i][n] = log[j][n]
```

No two different entries are ever committed at the same index. No server's committed prefix
disagrees with another's.

## Reproducing the broken commit rule (Raft paper, Figure 8)

Suppose a leader committed **any** entry once a majority stored it, including entries left
over from earlier terms. That looks harmless, but it isn't: such an entry can be on a
majority and still be overwritten later. The spec has a switch for this rule,
`BuggyCommit = TRUE`. With it, TLC finds this trace (`models/raft3_buggy.cfg`, printed by
`scripts/trace_table.py`):

| # | step | s1 | s2 | s3 | committed |
|--:|---|---|---|---|---|
| 1 | `Init` | F t0 `[·]` c0 | F t0 `[·]` c0 | F t0 `[·]` c0 | – |
| 2 | `Timeout(s1)` | C t1 `[·]` c0 | F t0 `[·]` c0 | F t0 `[·]` c0 | – |
| 3 | `UpdateTerm(s2, s1)` | C t1 `[·]` c0 | F t1 `[·]` c0 | F t0 `[·]` c0 | – |
| 4 | `Timeout(s2)` | C t1 `[·]` c0 | C t2 `[·]` c0 | F t0 `[·]` c0 | – |
| 5 | `RequestVote(s1, s3)` | C t1 `[·]` c0 | C t2 `[·]` c0 | F t1 `[·]` c0 | – |
| 6 | `RequestVote(s2, s3)` | C t1 `[·]` c0 | C t2 `[·]` c0 | F t2 `[·]` c0 | – |
| 7 | `BecomeLeader(s1)` | **L** t1 `[·]` c0 | C t2 `[·]` c0 | F t2 `[·]` c0 | – |
| 8 | `BecomeLeader(s2)` | **L** t1 `[·]` c0 | **L** t2 `[·]` c0 | F t2 `[·]` c0 | – |
| 9 | `ClientRequest(s1, k, v1)` | **L** t1 `[1:v1]` c0 | **L** t2 `[·]` c0 | F t2 `[·]` c0 | – |
| 10 | `UpdateTerm(s1, s2)` | F t2 `[1:v1]` c0 | **L** t2 `[·]` c0 | F t2 `[·]` c0 | – |
| 11 | `ClientRequest(s2, k, v1)` | F t2 `[1:v1]` c0 | **L** t2 `[2:v1]` c0 | F t2 `[·]` c0 | – |
| 12 | `Timeout(s1)` | C t3 `[1:v1]` c0 | **L** t2 `[2:v1]` c0 | F t2 `[·]` c0 | – |
| 13 | `UpdateTerm(s2, s1)` | C t3 `[1:v1]` c0 | F t3 `[2:v1]` c0 | F t2 `[·]` c0 | – |
| 14 | `RequestVote(s1, s3)` | C t3 `[1:v1]` c0 | F t3 `[2:v1]` c0 | F t3 `[·]` c0 | – |
| 15 | `Timeout(s2)` | C t3 `[1:v1]` c0 | C t4 `[2:v1]` c0 | F t3 `[·]` c0 | – |
| 16 | `BecomeLeader(s1)` | **L** t3 `[1:v1]` c0 | C t4 `[2:v1]` c0 | F t3 `[·]` c0 | – |
| 17 | `AppendEntries(s1, s3, 0)` | **L** t3 `[1:v1]` c0 | C t4 `[2:v1]` c0 | F t3 `[1:v1]` c0 | – |
| 18 | `RequestVote(s2, s3)` | **L** t3 `[1:v1]` c0 | C t4 `[2:v1]` c0 | F t4 `[1:v1]` c0 | – |
| 19 | `BecomeLeader(s2)` | **L** t3 `[1:v1]` c0 | **L** t4 `[2:v1]` c0 | F t4 `[1:v1]` c0 | – |
| 20 | `AdvanceCommitIndex(s1)` | **L** t3 `[1:v1]` **c1** | **L** t4 `[2:v1]` c0 | F t4 `[1:v1]` c0 | #1 = `1:v1` |
| 21 | `AppendEntries(s2, s1, 0)` | F t4 `[2:v1]` c1 | **L** t4 `[2:v1]` c0 | F t4 `[1:v1]` c0 | #1 = `1:v1` |
| 22 | `AdvanceCommitIndex(s2)` | F t4 `[2:v1]` c1 | **L** t4 `[2:v1]` **c1** | F t4 `[1:v1]` c0 | #1 = `1:v1` **and** #1 = `2:v1` ❌ |

Each server cell shows role (**L**eader, **C**andidate, **F**ollower), term, log as
`[term:value]`, and commit index.

The story in four beats:

```mermaid
sequenceDiagram
    participant s1
    participant s2
    participant s3
    Note over s1,s3: terms 1-2: s1 and s2 each lead briefly and write an entry at index 1<br/>s1 holds 1:v1 (term 1), s2 holds 2:v1 (term 2); neither replicates it
    Note over s1: term 3: s1 wins again (votes from s1, s3)
    s1->>s3: AppendEntries: index 1 = 1:v1
    Note over s1: majority {s1, s3} holds 1:v1, so it commits it<br/>(the broken rule: 1:v1 is from term 1, not 3)
    Note over s2: term 4: s2 wins (votes from s2, s3)<br/>its last entry (term 2) beats s3's (term 1)
    s2->>s1: AppendEntries: index 1 = 2:v1 (conflict, overwrite)
    Note over s1: s1's committed index 1 is now 2:v1
    Note over s2: s2 commits index 1 = 2:v1
    Note over s1,s3: two different entries committed at index 1: State Machine Safety violated
```

**Why the real rule prevents it.** At step 20, Raft's rule
(`log[i][n].term = currentTerm[i]`) would not let `s1` commit `1:v1`, because that entry is
from term 1 and `s1` leads term 3. `s1` would first have to append a term-3 entry and get it
onto a majority. Once that happens, no server with an older last term (like `s2`, last term 2)
can win an election. Committing the term-3 entry then commits `1:v1` with it, indirectly. With
`BuggyCommit = FALSE`, the same model (and the larger `raft3`) finds no violation.

## Refinement: Raft implements a key-value store

`KVStore.tla` is the spec a client would like to believe. There is one sequence of `Put`
commands, it only ever grows, and the store is what you get by applying it in order. There is
no replication, no terms and no leaders.

`RaftKV.tla` maps Raft's state onto it:

```mermaid
flowchart LR
    subgraph Raft["Raft (spec/Raft.tla)"]
      L1["log[s] and commitIndex[s]<br/>for every server"]
    end
    subgraph Map["refinement mapping (spec/RaftKV.tla)"]
      M1["applied = committed prefix of the server<br/>with the highest commitIndex, terms stripped"]
      M2["store = fold applied over an empty store"]
    end
    subgraph KV["KVStore (spec/KVStore.tla)"]
      K1["applied: a log of Puts that only grows"]
      K2["store: key -> value"]
    end
    L1 --> M1 --> K1
    M1 --> M2 --> K2
```

TLC checks `KV!Spec` as a property of Raft's behaviors. Every Raft step must either leave the
mapped state unchanged (a stuttering step) or extend `applied` with newly committed commands
without changing anything already applied (a KVStore `Apply` step). Run
`scripts/tlc.sh raft3_refinement`. With `BuggyCommit = TRUE` the refinement breaks too: the
behavior above rolls `applied` back from `<<Put(k, v1) from term 1>>` to a different entry at
index 1.

## Liveness: a leader is eventually elected

Safety says nothing bad happens. A spec that never elects anyone is perfectly safe, so we
also check that something good happens:

```tla
EventuallyLeader == <>(\E i \in Server : WorkingLeader(i))
LeaderRecovery   == []<>(\E i \in Server : WorkingLeader(i))   \* after every failure, again
```

A **working leader** is a leader that no server has moved past (its term is the highest
term).

**No protocol can promise this unconditionally.** If election timers keep firing at the worst
moment, candidates split the vote in every term forever. Raft's answer is randomized
timeouts: usually one server times out alone, wins, and starts sending heartbeats before
anyone else times out. `LiveSpec` states that as explicit assumptions:

| Assumption | In the spec |
|---|---|
| Timers fire only when there is no working leader and no election in progress that can still be won | `TimeoutLive`: guard `~\E s : WorkingLeader(s) \/ CanStillWin(s)` |
| Eventually, the server that fires first is one that could win (its log is at least as up to date as a majority's) | `TimeoutLive`: guard `Electable(i)` |
| Messages are eventually delivered: a vote, promotion or term update that stays possible eventually happens | `WF_vars(RequestVote(i, j))`, `WF_vars(BecomeLeader(i))`, `WF_vars(UpdateTerm(i, j))`, `WF_vars(TimeoutLive(i))` |
| Leaders may crash and restart, a bounded number of times | `LeaderFails(i)`, bounded by `MaxTerm` |

`live3` and `live5` check both properties under these assumptions.

**Dropping the assumptions breaks liveness.** `NaiveLiveSpec` keeps the fairness but lets
any server time out at any moment. `live3_naive` checks it, and TLC reports this behavior:

| # | step | s1 | s2 | s3 |
|--:|---|---|---|---|
| 1 | `Init` | F t0 | F t0 | F t0 |
| 2 | `Timeout(s3)` | F t0 | F t0 | C t1 |
| 3 | `Timeout(s3)` | F t0 | F t0 | C t2 |
| 4 | `Timeout(s1)` | C t1 | F t0 | C t2 |
| 5 | `RequestVote(s1, s2)` | C t1 | F t1 (voted s1) | C t2 |
| 6 | `Timeout(s2)` | C t1 | C t2 | C t2 |
| 7 | `Timeout(s1)` | C t2 | C t2 | C t2 |
| … | nothing more can happen | C t2 | C t2 | C t2 |

Every server ends up a candidate in the last term, each having voted for itself, so nobody
can collect a second vote and no leader is ever elected. Each step is allowed by the
fairness conditions: whenever someone was about to win, another timer fired first. That is
exactly the scenario randomized timeouts make unlikely, and it shows the timeout assumption
in `LiveSpec` is doing real work.

## What the model leaves out

- **Messages are not modeled individually.** Bugs that need a lost, duplicated or reordered
  message are out of scope, for example acting on a stale reply after the term changed.
- **No membership changes, snapshots or log compaction.**
- **Persistence is assumed.** Crash and restart keep `currentTerm`, `votedFor`, the log and
  the commit index.
- **Bounded models.** Results hold for all states within each model's bounds (servers, terms,
  log length, values). Larger bounds give more confidence but take longer to check.

## Using the model for your own project

[docs/using-this-model.md](docs/using-this-model.md) shows how to map your Raft handlers to the
spec's actions, encode your variant (a different commit rule, a missing check), run TLC on
it, and turn a counterexample into a deterministic test for your implementation.

## References

- Diego Ongaro and John Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014. Section 5 and Figure 8.
- Diego Ongaro, *Consensus: Bridging Theory and Practice*, PhD thesis, Stanford, 2014. The
  appendix has the original TLA+ spec, which models messages explicitly.
- Leslie Lamport, *Specifying Systems*, Addison-Wesley, 2002.
- The TLA+ tools: <https://github.com/tlaplus/tlaplus>.
