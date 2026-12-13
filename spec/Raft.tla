-------------------------------- MODULE Raft --------------------------------
(***************************************************************************)
(* Raft leader election and log replication.                               *)
(*                                                                         *)
(* Modeling choices (see README for the reasoning behind each):            *)
(*                                                                         *)
(*  - Atomic RPCs. A request and its reply happen in one step: a vote is   *)
(*    asked and granted, or an AppendEntries is sent, applied and          *)
(*    acknowledged, in a single transition. This keeps the state space     *)
(*    small enough to check 5-server models, at the cost of not modeling   *)
(*    lost, duplicated or reordered messages (a stale reply is the same    *)
(*    as one that never arrived, which the nondeterministic `prev` choice  *)
(*    in AppendEntries already covers for safety).                         *)
(*                                                                         *)
(*  - Terms are learned through UpdateTerm(i, j): any server may learn the *)
(*    term of any other server at any time, the way a term is piggybacked  *)
(*    on every RPC and reply in the real protocol.                         *)
(*                                                                         *)
(*  - The leader's nextIndex is not tracked. AppendEntries picks any       *)
(*    `prev` index whose consistency check passes, which includes every    *)
(*    value nextIndex could take, so safety results carry over.            *)
(*                                                                         *)
(*  - Bounded: MaxTerm and MaxLogLen keep the model finite.                *)
(*                                                                         *)
(*  - Two ghost variables, `elected` and `committed`, record history so    *)
(*    the safety properties can be stated as plain invariants.             *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    Server,      \* the set of server ids
    Key, Val,    \* client commands are Put(key, val)
    Nil,         \* "no vote yet"
    MaxTerm,     \* largest term a server may reach
    MaxLogLen,   \* longest log a leader may build
    BuggyCommit  \* TRUE: a leader may commit an entry from an earlier term
                 \* just by counting replicas (the rule Raft's Figure 8 forbids)

ASSUME /\ Nil \notin Server
       /\ MaxTerm \in Nat /\ MaxLogLen \in Nat
       /\ BuggyCommit \in BOOLEAN

Follower  == "Follower"
Candidate == "Candidate"
Leader    == "Leader"

VARIABLES
    currentTerm,   \* currentTerm[s]: latest term s has seen            (persistent)
    state,         \* state[s]: Follower, Candidate or Leader
    votedFor,      \* votedFor[s]: who s voted for in currentTerm[s]    (persistent)
    log,           \* log[s]: sequence of [term, key, val] entries      (persistent)
    commitIndex,   \* commitIndex[s]: highest index s knows is committed
    votesGranted,  \* votesGranted[s]: servers that voted for candidate s this term
    matchIndex,    \* matchIndex[l][s]: highest index leader l knows s holds
    elected,       \* ghost: set of <<term, server>>, one per election won
    committed      \* ghost: set of [index, term, entry]: entries a leader committed, and in which term

serverVars == <<currentTerm, state, votedFor>>
vars == <<currentTerm, state, votedFor, log, commitIndex,
          votesGranted, matchIndex, elected, committed>>

-----------------------------------------------------------------------------
(* Helpers *)

Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a > b THEN a ELSE b

Entry == [term : 1..MaxTerm, key : Key, val : Val]

\* A quorum is any strict majority of servers.
Quorum == {Q \in SUBSET Server : 2 * Cardinality(Q) > Cardinality(Server)}

LastTerm(lg) == IF Len(lg) = 0 THEN 0 ELSE lg[Len(lg)].term

\* Election restriction (Raft paper 5.4.1): i's log is at least as up to date as j's.
UpToDate(i, j) ==
    \/ LastTerm(log[i]) > LastTerm(log[j])
    \/ /\ LastTerm(log[i]) = LastTerm(log[j])
       /\ Len(log[i]) >= Len(log[j])

IsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(t, 1, Len(s)) = s

-----------------------------------------------------------------------------
(* Initial state *)

Init ==
    /\ currentTerm  = [s \in Server |-> 0]
    /\ state        = [s \in Server |-> Follower]
    /\ votedFor     = [s \in Server |-> Nil]
    /\ log          = [s \in Server |-> << >>]
    /\ commitIndex  = [s \in Server |-> 0]
    /\ votesGranted = [s \in Server |-> {}]
    /\ matchIndex   = [l \in Server |-> [s \in Server |-> 0]]
    /\ elected      = {}
    /\ committed    = {}

-----------------------------------------------------------------------------
(* Actions *)

\* i learns that j has a higher term (from any RPC or reply) and steps down.
UpdateTerm(i, j) ==
    /\ currentTerm[j] > currentTerm[i]
    /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[j]]
    /\ state'       = [state EXCEPT ![i] = Follower]
    /\ votedFor'    = [votedFor EXCEPT ![i] = Nil]
    /\ UNCHANGED <<log, commitIndex, votesGranted, matchIndex, elected, committed>>

\* i's election timer fires: start an election in the next term.
Timeout(i) ==
    /\ state[i] \in {Follower, Candidate}
    /\ currentTerm[i] < MaxTerm
    /\ currentTerm'  = [currentTerm EXCEPT ![i] = @ + 1]
    /\ state'        = [state EXCEPT ![i] = Candidate]
    /\ votedFor'     = [votedFor EXCEPT ![i] = i]
    /\ votesGranted' = [votesGranted EXCEPT ![i] = {i}]
    /\ UNCHANGED <<log, commitIndex, matchIndex, elected, committed>>

\* Candidate i asks j for a vote and j grants it (request and reply in one step).
\* A refused vote changes nothing, except that j may learn i's term, which
\* UpdateTerm(j, i) already covers.
RequestVote(i, j) ==
    /\ state[i] = Candidate
    /\ j # i
    /\ j \notin votesGranted[i]
    /\ currentTerm[j] <= currentTerm[i]   \* otherwise i steps down via UpdateTerm(i, j)
    /\ currentTerm[j] < currentTerm[i] \/ votedFor[j] = Nil   \* one vote per term
    /\ UpToDate(i, j)
    /\ currentTerm'  = [currentTerm EXCEPT ![j] = currentTerm[i]]
    /\ state'        = [state EXCEPT ![j] = Follower]
    /\ votedFor'     = [votedFor EXCEPT ![j] = i]
    /\ votesGranted' = [votesGranted EXCEPT ![i] = @ \cup {j}]
    /\ UNCHANGED <<log, commitIndex, matchIndex, elected, committed>>

\* Candidate i has votes from a quorum and becomes leader.
BecomeLeader(i) ==
    /\ state[i] = Candidate
    /\ votesGranted[i] \in Quorum
    /\ state'      = [state EXCEPT ![i] = Leader]
    /\ matchIndex' = [matchIndex EXCEPT ![i] = [s \in Server |-> 0]]
    /\ elected'    = elected \cup {<<currentTerm[i], i>>}
    /\ UNCHANGED <<currentTerm, votedFor, log, commitIndex, votesGranted, committed>>

\* Leader i accepts Put(k, v) from a client and appends it to its own log.
ClientRequest(i, k, v) ==
    /\ state[i] = Leader
    /\ Len(log[i]) < MaxLogLen
    /\ log' = [log EXCEPT ![i] = Append(@, [term |-> currentTerm[i], key |-> k, val |-> v])]
    /\ UNCHANGED <<serverVars, commitIndex, votesGranted, matchIndex, elected, committed>>

\* Leader i sends j an AppendEntries whose consistency check passes at index
\* `prev`, carrying at most one entry (prev + 1), and j acknowledges it.
\* With prev = Len(log[i]) it is a heartbeat that only carries the commit index.
\* A request that fails the check changes nothing (the leader retries with a
\* smaller prev), so it is not modeled as a separate step.
AppendEntries(i, j, prev) ==
    /\ state[i] = Leader
    /\ j # i
    /\ currentTerm[j] <= currentTerm[i]   \* otherwise i steps down via UpdateTerm(i, j)
    /\ prev <= Len(log[i])
    /\ prev <= Len(log[j])
    /\ prev > 0 => log[j][prev].term = log[i][prev].term   \* consistency check
    /\ LET last   == IF prev < Len(log[i]) THEN prev + 1 ELSE prev
           newLog == IF last = prev THEN log[j]            \* heartbeat
                     ELSE IF /\ Len(log[j]) >= last
                             /\ log[j][last].term = log[i][last].term
                          THEN log[j]                      \* already has it
                     ELSE Append(SubSeq(log[j], 1, prev), log[i][last])  \* drop conflicts, append
       IN
       /\ currentTerm' = [currentTerm EXCEPT ![j] = currentTerm[i]]
       /\ state'       = [state EXCEPT ![j] = Follower]
       /\ votedFor'    = IF currentTerm[j] < currentTerm[i]
                         THEN [votedFor EXCEPT ![j] = Nil] ELSE votedFor
       /\ log'         = [log EXCEPT ![j] = newLog]
       /\ commitIndex' = [commitIndex EXCEPT ![j] = Max(@, Min(commitIndex[i], last))]
       /\ matchIndex'  = [matchIndex EXCEPT ![i][j] = Max(@, last)]
    /\ UNCHANGED <<votesGranted, elected, committed>>

\* The leader itself always holds its own log.
Replicas(i, n) == {i} \cup {s \in Server : matchIndex[i][s] >= n}

\* Leader i commits up to index n once a quorum holds entry n.
\* Raft's rule: only entries from the leader's current term are committed by
\* counting replicas; earlier entries become committed indirectly.
AdvanceCommitIndex(i) ==
    /\ state[i] = Leader
    /\ \E n \in (commitIndex[i] + 1)..Len(log[i]) :
        /\ Replicas(i, n) \in Quorum
        /\ BuggyCommit \/ log[i][n].term = currentTerm[i]
        /\ commitIndex' = [commitIndex EXCEPT ![i] = n]
        /\ committed'   = committed \cup
               {[index |-> m, term |-> currentTerm[i], entry |-> log[i][m]] :
                    m \in (commitIndex[i] + 1)..n}
    /\ UNCHANGED <<serverVars, log, votesGranted, matchIndex, elected>>

-----------------------------------------------------------------------------
(* Safety specification: any server may time out at any time, which models *)
(* crashes, partitions and slow networks as far as safety is concerned.    *)

Next ==
    \/ \E i, j \in Server : UpdateTerm(i, j)
    \/ \E i \in Server : Timeout(i)
    \/ \E i, j \in Server : RequestVote(i, j)
    \/ \E i \in Server : BecomeLeader(i)
    \/ \E i \in Server, k \in Key, v \in Val : ClientRequest(i, k, v)
    \/ \E i, j \in Server, prev \in 0..MaxLogLen : AppendEntries(i, j, prev)
    \/ \E i \in Server : AdvanceCommitIndex(i)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Safety properties *)

TypeOK ==
    /\ currentTerm  \in [Server -> 0..MaxTerm]
    /\ state        \in [Server -> {Follower, Candidate, Leader}]
    /\ votedFor     \in [Server -> Server \cup {Nil}]
    /\ \A s \in Server : log[s] \in Seq(Entry) /\ Len(log[s]) <= MaxLogLen
    /\ commitIndex  \in [Server -> 0..MaxLogLen]
    /\ votesGranted \in [Server -> SUBSET Server]
    /\ matchIndex   \in [Server -> [Server -> 0..MaxLogLen]]

\* Election Safety: at most one leader is elected in a given term.
ElectionSafety ==
    \A e1, e2 \in elected : e1[1] = e2[1] => e1[2] = e2[2]

\* Log Matching: if two logs have an entry with the same index and term,
\* the logs are identical up to and including that index.
LogMatching ==
    \A i, j \in Server :
        \A n \in 1..Min(Len(log[i]), Len(log[j])) :
            log[i][n].term = log[j][n].term =>
                SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)

\* Leader Append-Only: a leader never overwrites or deletes its own entries.
\* (An action property, checked with PROPERTY.)
LeaderAppendOnly ==
    [][\A i \in Server :
          (state[i] = Leader /\ state'[i] = Leader) => IsPrefix(log[i], log'[i])]_vars

\* Leader Completeness: an entry committed in term t is in the log of every
\* leader of a later term.
LeaderCompleteness ==
    \A c \in committed :
        \A i \in Server :
            (state[i] = Leader /\ currentTerm[i] > c.term) =>
                /\ c.index <= Len(log[i])
                /\ log[i][c.index] = c.entry

\* State Machine Safety: no two different entries are ever committed at the
\* same index, and servers never apply different entries at the same index.
StateMachineSafety ==
    /\ \A c, d \in committed : c.index = d.index => c.entry = d.entry
    /\ \A i \in Server : commitIndex[i] <= Len(log[i])
    /\ \A i, j \in Server :
           \A n \in 1..Min(commitIndex[i], commitIndex[j]) :
               n <= Len(log[i]) /\ n <= Len(log[j]) => log[i][n] = log[j][n]

-----------------------------------------------------------------------------
(* Liveness.                                                               *)
(*                                                                         *)
(* No protocol can guarantee a leader if timers keep firing at the worst   *)
(* moment: two candidates can split the vote forever. Raft escapes this    *)
(* with randomized election timeouts, which make it likely that one server *)
(* times out alone, wins, and starts sending heartbeats before anyone else *)
(* times out. LiveSpec states that assumption explicitly:                  *)
(*                                                                         *)
(*  - a server's timer fires only when there is no working leader and no   *)
(*    election in progress that can still be won (randomized timeouts);    *)
(*  - and only on a server that could win (its log is at least as up to    *)
(*    date as a quorum's), standing for "eventually such a server fires    *)
(*    first", which randomization makes true with probability 1;           *)
(*  - every vote, promotion and term update that stays possible eventually *)
(*    happens (weak fairness), i.e. messages are eventually delivered;     *)
(*  - leaders may fail (LeaderFails) a bounded number of times.            *)
(*                                                                         *)
(* NaiveLiveSpec drops the first two assumptions; TLC then finds a         *)
(* behavior with split votes in every term and no leader ever (see the     *)
(* README).                                                                *)
-----------------------------------------------------------------------------

\* The highest term any server has reached.
MaxCurrentTerm == CHOOSE t \in {currentTerm[s] : s \in Server} :
                      \A s \in Server : currentTerm[s] <= t

\* A leader that no server has moved past.
WorkingLeader(i) == state[i] = Leader /\ currentTerm[i] = MaxCurrentTerm

\* j would grant candidate i its vote if asked now.
WouldVote(j, i) ==
    /\ currentTerm[j] <= currentTerm[i]
    /\ currentTerm[j] < currentTerm[i] \/ votedFor[j] \in {Nil, i}
    /\ UpToDate(i, j)

\* Candidate i can still collect a quorum of votes in its term.
CanStillWin(i) ==
    /\ state[i] = Candidate
    /\ currentTerm[i] = MaxCurrentTerm
    /\ \E Q \in Quorum : \A j \in Q : j \in votesGranted[i] \/ WouldVote(j, i)

\* i's log is at least as up to date as a quorum's, so i could win an election.
Electable(i) == \E Q \in Quorum : \A j \in Q : UpToDate(i, j)

TimeoutLive(i) ==
    /\ ~\E s \in Server : WorkingLeader(s) \/ CanStillWin(s)
    /\ Electable(i)
    /\ Timeout(i)

\* The leader crashes and restarts as a follower (persistent state survives;
\* commitIndex is kept too, as if the applied state machine were persisted).
\* Bounded by the term budget so that a successor can still be elected.
LeaderFails(i) ==
    /\ state[i] = Leader
    /\ currentTerm[i] < MaxTerm
    /\ state' = [state EXCEPT ![i] = Follower]
    /\ UNCHANGED <<currentTerm, votedFor, log, commitIndex,
                   votesGranted, matchIndex, elected, committed>>

LiveNext ==
    \/ \E i, j \in Server : UpdateTerm(i, j)
    \/ \E i \in Server : TimeoutLive(i)
    \/ \E i, j \in Server : RequestVote(i, j)
    \/ \E i \in Server : BecomeLeader(i)
    \/ \E i \in Server, k \in Key, v \in Val : ClientRequest(i, k, v)
    \/ \E i, j \in Server, prev \in 0..MaxLogLen : AppendEntries(i, j, prev)
    \/ \E i \in Server : AdvanceCommitIndex(i)
    \/ \E i \in Server : LeaderFails(i)

ElectionFairness(TO(_)) ==
    /\ \A i \in Server : WF_vars(TO(i)) /\ WF_vars(BecomeLeader(i))
    /\ \A i, j \in Server : WF_vars(RequestVote(i, j)) /\ WF_vars(UpdateTerm(i, j))

LiveSpec == Init /\ [][LiveNext]_vars /\ ElectionFairness(TimeoutLive)

\* Same fairness, but timers may fire at any moment on any server.
NaiveLiveNext ==
    \/ \E i, j \in Server : UpdateTerm(i, j)
    \/ \E i \in Server : Timeout(i)
    \/ \E i, j \in Server : RequestVote(i, j)
    \/ \E i \in Server : BecomeLeader(i)

NaiveLiveSpec == Init /\ [][NaiveLiveNext]_vars /\ ElectionFairness(Timeout)

\* Liveness properties

LeaderExists == \E i \in Server : WorkingLeader(i)

\* A leader is eventually elected.
EventuallyLeader == <>LeaderExists

\* After every leader failure, a new leader is eventually elected.
LeaderRecovery == []<>LeaderExists

=============================================================================
