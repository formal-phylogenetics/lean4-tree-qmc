module

public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.Detach

/-!
# The divide-and-conquer framework

Han, Molloy 2023, Results, "Overview of TREE-QMC method", and Supplemental Materials, Section 1
("Subproblems and Artificial Taxa", Fig. S1), the framework of wQMC (Snir, Rao 2010; Avni et al.
2014) that TREE-QMC builds on. Unrooted trees are given by the sides of their splits
(`Phylogenetics.IsUnrootedTree`).

* `Satisfied`, `Violated`, `Untouched`, `Deferred`: the four cases of a quartet `A, B | C, D`
  relative to a bipartition `E | F` of the labels; `supp_quartet_cases`: each quartet on four
  labels is in exactly one.
* `supp_discard`: a satisfied quartet is displayed, and a violated one is not, by every tree that
  displays `E | F`: "it will be satisfied or violated regardless of the bipartitions produced at
  future steps in the divide phase".
* `main_recursion_base`: "The recursion terminates when the subproblem has three or fewer taxa, as
  there is only one possible tree that can be returned."
* `conquer`, `main_conquer`: "At each step in the conquer phase, trees for complementary
  subproblems are connected at the related artificial taxa": the subproblem on `E` has the species
  of `E` and an artificial taxon (`none`) standing for the others, and the two trees joined there
  give a tree on all the species that displays `E | F`, binary if both are.
-/

@[expose] public section

namespace TreeQmc

open Finset Phylogenetics

section Cases

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The quartet `A, B | C, D` is *satisfied* by the bipartition `E | F` (`F = Eᶜ`): `A, B ∈ E` and
`C, D ∈ F`, or the reverse. -/
def Satisfied (E : Finset L) (A B C D : L) : Prop :=
  (A ∈ E ∧ B ∈ E ∧ C ∈ Eᶜ ∧ D ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ B ∈ Eᶜ ∧ C ∈ E ∧ D ∈ E)

/-- The quartet `A, B | C, D` is *violated* by `E | F`: `A, C ∈ E` and `B, D ∈ F`, or `A, D ∈ E`
and `B, C ∈ F`, or the reverse of either. -/
def Violated (E : Finset L) (A B C D : L) : Prop :=
  (A ∈ E ∧ C ∈ E ∧ B ∈ Eᶜ ∧ D ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ C ∈ Eᶜ ∧ B ∈ E ∧ D ∈ E) ∨
    (A ∈ E ∧ D ∈ E ∧ B ∈ Eᶜ ∧ C ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ D ∈ Eᶜ ∧ B ∈ E ∧ C ∈ E)

/-- The quartet `A, B | C, D` is *untouched* by `E | F`: `|{A, B, C, D} ∩ E| = 4` or
`|{A, B, C, D} ∩ F| = 4`. -/
def Untouched (E : Finset L) (A B C D : L) : Prop :=
  (({A, B, C, D} : Finset L) ∩ E).card = 4 ∨ (({A, B, C, D} : Finset L) ∩ Eᶜ).card = 4

/-- The quartet `A, B | C, D` is *deferred* by `E | F`: `|{A, B, C, D} ∩ E| = 3` or
`|{A, B, C, D} ∩ F| = 3`. -/
def Deferred (E : Finset L) (A B C D : L) : Prop :=
  (({A, B, C, D} : Finset L) ∩ E).card = 3 ∨ (({A, B, C, D} : Finset L) ∩ Eᶜ).card = 3

/-- `supp:quartet-cases`: a quartet on four labels is in exactly one of the four cases. -/
theorem supp_quartet_cases (E : Finset L) {A B C D : L}
    (h4 : ({A, B, C, D} : Finset L).card = 4) :
    (Satisfied E A B C D ∨ Violated E A B C D ∨ Untouched E A B C D ∨ Deferred E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Violated E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Untouched E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Deferred E A B C D) ∧
      ¬ (Violated E A B C D ∧ Untouched E A B C D) ∧
      ¬ (Violated E A B C D ∧ Deferred E A B C D) ∧
      ¬ (Untouched E A B C D ∧ Deferred E A B C D) := by
  sorry

/-- `supp:discard`: "If the quartet is satisfied or violated, it is discarded because it will be
satisfied or violated regardless of the bipartitions produced at future steps": every tree that
displays the bipartition `E | F` displays the satisfied quartets and none of the violated ones. -/
theorem supp_discard {T : Finset (Finset L)} (hT : IsUnrootedTree T) {E : Finset L} (hE : E ∈ T)
    {A B C D : L} (h4 : ({A, B, C, D} : Finset L).card = 4) :
    (Satisfied E A B C D → Displays T (quartetTree A B C D h4)) ∧
      (Violated E A B C D → ¬ Displays T (quartetTree A B C D h4)) := by
  sorry

/-- `main:recursion-base`: on three or fewer taxa there is only one unrooted tree. -/
theorem main_recursion_base (hL : Fintype.card L ≤ 3) {T T' : Finset (Finset L)}
    (hT : IsUnrootedTree T) (hT' : IsUnrootedTree T') : T = T' := by
  sorry

end Cases

section Conquer

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A side of a split of the tree of the subproblem on `E`, whose taxa are the species of `E` and an
artificial taxon (`none`) standing for the other species, lifted to the species: a species of `E`
is on the side when its leaf is, and a species outside `E` when the artificial taxon is. -/
def liftSide (E : Finset S) (A : Finset (Option E)) : Finset S :=
  univ.filter fun x => if hx : x ∈ E then some ⟨x, hx⟩ ∈ A else none ∈ A

/-- The conquer step: the trees `T₁` of the subproblem on `E` and `T₂` of the subproblem on `Eᶜ`,
connected at their artificial taxa. -/
def conquer (E : Finset S) (T₁ : Finset (Finset (Option E)))
    (T₂ : Finset (Finset (Option (Eᶜ : Finset S)))) : Finset (Finset S) :=
  T₁.image (liftSide E) ∪ T₂.image (liftSide Eᶜ)

/-- `main:conquer`: connecting the trees of two complementary subproblems at their artificial taxa
gives a tree on all the species, which displays the bipartition `E | F`, and is binary when both
are. -/
theorem main_conquer {E : Finset S} (hE : E.Nonempty) (hF : Eᶜ.Nonempty)
    {T₁ : Finset (Finset (Option E))} {T₂ : Finset (Finset (Option (Eᶜ : Finset S)))}
    (h₁ : IsUnrootedTree T₁) (h₂ : IsUnrootedTree T₂) :
    IsUnrootedTree (conquer E T₁ T₂) ∧ E ∈ conquer E T₁ T₂ ∧
      (IsBinaryTree T₁ → IsBinaryTree T₂ → IsBinaryTree (conquer E T₁ T₂)) := by
  sorry

end Conquer

end TreeQmc
