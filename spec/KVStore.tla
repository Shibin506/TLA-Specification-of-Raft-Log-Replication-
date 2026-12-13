------------------------------ MODULE KVStore ------------------------------
(***************************************************************************)
(* A key-value store, specified with no replication at all: there is one   *)
(* sequence of Put commands that only ever grows, and the store is what    *)
(* you get by applying them in order. This is what a client of a           *)
(* replicated KV service should be able to believe.                        *)
(*                                                                         *)
(* RaftKV.tla shows that Raft implements this spec (a refinement): map     *)
(* Raft's committed log to `applied` and every Raft behavior becomes a     *)
(* behavior allowed here.                                                  *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Key, Val, NoVal

ASSUME NoVal \notin Val

VARIABLES applied,  \* the Put commands applied so far, in order
          store     \* store[k]: the current value of key k

vars == <<applied, store>>

Command == [key : Key, val : Val]

\* The store you get by applying ops in order, starting from an empty store.
RECURSIVE StoreOf(_)
StoreOf(ops) ==
    IF ops = << >> THEN [k \in Key |-> NoVal]
    ELSE LET prev == StoreOf(SubSeq(ops, 1, Len(ops) - 1))
             op   == ops[Len(ops)]
         IN [prev EXCEPT ![op.key] = op.val]

Init ==
    /\ applied = << >>
    /\ store = [k \in Key |-> NoVal]

\* One step applies one or more new commands after the ones already applied.
\* Nothing that was applied is ever changed or taken back.
Apply ==
    /\ Len(applied') > Len(applied)
    /\ SubSeq(applied', 1, Len(applied)) = applied
    /\ \A n \in 1..Len(applied') : applied'[n] \in Command
    /\ store' = StoreOf(applied')

Spec == Init /\ [][Apply]_vars

TypeOK ==
    /\ \A n \in 1..Len(applied) : applied[n] \in Command
    /\ store \in [Key -> Val \cup {NoVal}]

StoreMatchesLog == store = StoreOf(applied)

=============================================================================
