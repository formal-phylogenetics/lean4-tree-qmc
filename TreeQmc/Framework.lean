module

public import Phylogenetics.Tree.Amalgamation.Cases
public import Phylogenetics.Tree.Amalgamation.Conquer

/-!
# The divide-and-conquer framework

Han, Molloy 2023, Results, "Overview of TREE-QMC method", and Supplemental Materials, Section 1
("Subproblems and Artificial Taxa", Fig. S1), the framework of wQMC (Snir, Rao 2010; Avni et al.
2014) that TREE-QMC builds on. The root library formalizes it, in the namespace
`Phylogenetics.Amalgamation` (`Phylogenetics/Tree/Amalgamation/Cases.lean` and `Conquer.lean`):

* `Satisfied`, `Violated`, `Unaffected` (the paper's *untouched* quartets), `Deferred`: the four
  cases of a quartet `A, B | C, D` relative to a bipartition `E | F` of the labels;
  `quartet_cases` (`supp:quartet-cases`): each quartet on four labels is in exactly one.
* `discard` (`supp:discard`): a satisfied quartet is displayed, and a violated one is not, by every
  tree that displays `E | F`: "it will be satisfied or violated regardless of the bipartitions
  produced at future steps in the divide phase".
* `eq_of_card_le_three` (`main:recursion-base`): "The recursion terminates when the subproblem has
  three or fewer taxa, as there is only one possible tree that can be returned."
* `conquer`, `conquer_spec` (`main:conquer`): "At each step in the conquer phase, trees for
  complementary subproblems are connected at the related artificial taxa": the subproblem on `E`
  has the species of `E` and an artificial taxon (`none`) standing for the others, and the two
  trees joined there give a tree on all the species that displays `E | F`, binary if both are.

The names of the namespace `TreeQmc` below are deprecated aliases of these.
-/

@[expose] public section

@[deprecated (since := "2026-12-14")]
alias TreeQmc.Satisfied := Phylogenetics.Amalgamation.Satisfied

@[deprecated (since := "2026-12-14")]
alias TreeQmc.Violated := Phylogenetics.Amalgamation.Violated

@[deprecated (since := "2026-12-14")]
alias TreeQmc.Untouched := Phylogenetics.Amalgamation.Unaffected

@[deprecated (since := "2026-12-14")]
alias TreeQmc.Deferred := Phylogenetics.Amalgamation.Deferred

@[deprecated (since := "2026-12-14")]
alias TreeQmc.supp_quartet_cases := Phylogenetics.Amalgamation.quartet_cases

@[deprecated (since := "2026-12-14")]
alias TreeQmc.supp_discard := Phylogenetics.Amalgamation.discard

@[deprecated (since := "2026-12-14")]
alias TreeQmc.main_recursion_base := Phylogenetics.Amalgamation.eq_of_card_le_three

@[deprecated (since := "2026-12-14")]
alias TreeQmc.liftSide := Phylogenetics.Amalgamation.liftSide

@[deprecated (since := "2026-12-14")]
alias TreeQmc.conquer := Phylogenetics.Amalgamation.conquer

@[deprecated (since := "2026-12-14")]
alias TreeQmc.main_conquer := Phylogenetics.Amalgamation.conquer_spec

end
