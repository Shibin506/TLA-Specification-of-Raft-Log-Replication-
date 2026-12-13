------------------------------- MODULE RaftKV -------------------------------
(***************************************************************************)
(* Refinement mapping from Raft to KVStore.                                *)
(*                                                                         *)
(*   applied  <-  the committed prefix of the log of the server with the   *)
(*                highest commitIndex, with terms stripped                 *)
(*   store    <-  the store you get by applying that prefix                *)
(*                                                                         *)
(* Every Raft step either leaves this unchanged (a stuttering step for     *)
(* KVStore) or extends it with newly committed commands (a KVStore Apply). *)
(* TLC checks this as the property KV!Spec.                                *)
(*                                                                         *)
(* With the correct commit rule all servers agree on committed prefixes,   *)
(* so it does not matter which most-advanced server the mapping reads.     *)
(***************************************************************************)
EXTENDS Raft

CONSTANT NoVal

\* A server whose commitIndex is the highest.
Furthest == CHOOSE i \in Server : \A j \in Server : commitIndex[i] >= commitIndex[j]

AppliedLog ==
    LET i == Furthest
    IN [n \in 1..Min(commitIndex[i], Len(log[i])) |->
            [key |-> log[i][n].key, val |-> log[i][n].val]]

\* The same fold as KVStore!StoreOf (repeated here because a module cannot
\* use an instance's operators inside that instance's own substitutions).
RECURSIVE Fold(_)
Fold(ops) ==
    IF ops = << >> THEN [k \in Key |-> NoVal]
    ELSE [Fold(SubSeq(ops, 1, Len(ops) - 1)) EXCEPT ![ops[Len(ops)].key] = ops[Len(ops)].val]

KV == INSTANCE KVStore WITH applied <- AppliedLog,
                            store   <- Fold(AppliedLog)

KVSpec == KV!Spec

=============================================================================
