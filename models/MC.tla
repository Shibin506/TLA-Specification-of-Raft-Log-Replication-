--------------------------------- MODULE MC ---------------------------------
(* Model-checking harness: symmetry and the refinement property. *)
EXTENDS RaftKV, TLC

ServerSymmetry == Permutations(Server)

=============================================================================
