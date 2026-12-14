module

public import Phylogenetics.Tree.Splits
public import Phylogenetics.Hierarchy.Counts

/-!
# The evaluation criteria

Han, Molloy 2023, Results, "Evaluation criteria".

* `main_rf_fn`: "Because the true and estimated species trees are both binary, the RF error rate is
  equivalent to false negative error rate (i.e., the fraction of the internal branches in the true
  species tree that are missing from the estimated species tree)."
* `main_quartet_score`: "The quartet score is the number of quartets in the input gene trees that
  are displayed by the output species tree (divided by the total number of quartets in the gene
  trees). This quantity is simply the (normalized) MQSST objective function, so higher quartet
  scores imply a better solution to MQSST."

Trees are given by the sides of their splits (`Phylogenetics.IsBinaryTree`), so each internal
branch has two sides in `internalSides`.
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The normalized Robinson-Foulds distance between the trees `T` and `T'`: the internal branches of
one missing from the other, over the internal branches of both. -/
def rfRate (T T' : Finset (Finset X)) : ℝ :=
  ((internalSides T \ internalSides T').card + (internalSides T' \ internalSides T).card : ℝ) /
    ((internalSides T).card + (internalSides T').card : ℝ)

/-- The false negative rate of the estimated tree `T'` for the true tree `T`: the fraction of the
internal branches of `T` missing from `T'`. -/
def fnRate (T T' : Finset (Finset X)) : ℝ :=
  ((internalSides T \ internalSides T').card : ℝ) / ((internalSides T).card : ℝ)

/-- The sides of a tree on at least two taxa that are not internal are the singletons and their
complements, whatever the tree. -/
private theorem filter_not_internal {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hX : 2 ≤ Fintype.card X) :
    T.filter (fun A => ¬ (2 ≤ A.card ∧ 2 ≤ Aᶜ.card)) =
      univ.filter (fun A : Finset X => A.card = 1 ∨ Aᶜ.card = 1) := by
  have hSF := hT.isSplitFamily hX
  ext A
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hA, hn⟩
    have h1 := card_pos.2 (hSF.nonempty A hA)
    have h2 := card_pos.2 (hSF.compl_nonempty A hA)
    omega
  · rintro (h | h)
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h
      exact ⟨hSF.singleton_mem x, by omega⟩
    · obtain ⟨x, hx⟩ := card_eq_one.1 h
      refine ⟨?_, by omega⟩
      have := hSF.compl_mem _ (hSF.singleton_mem x)
      rwa [← hx, compl_compl] at this

/-- Two binary trees on the same taxa have the same number of internal sides: both have
`2(2n - 3)` sides, of which the singletons and their complements are not internal. -/
private theorem card_internalSides_eq {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (hT' : IsBinaryTree T') : (internalSides T).card = (internalSides T').card := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
    obtain ⟨H', hH', rfl⟩ := isBinaryTree_iff.1 hT'
    have hu : IsUnrootedTree (unroot H) := ⟨H, hH.1, rfl⟩
    have hu' : IsUnrootedTree (unroot H') := ⟨H', hH'.1, rfl⟩
    have e := card_filter_add_card_filter_not (s := unroot H)
      (fun A : Finset X => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card)
    have e' := card_filter_add_card_filter_not (s := unroot H')
      (fun A : Finset X => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card)
    rw [filter_not_internal hu hX, counts_card_unroot hH hX] at e
    rw [filter_not_internal hu' hX, counts_card_unroot hH' hX] at e'
    unfold internalSides
    omega
  · have hempty : ∀ {T : Finset (Finset X)}, IsBinaryTree T → T = ∅ := by
      intro T hT
      obtain ⟨H, hH, rfl, -⟩ := hT
      exact eq_empty_of_forall_notMem fun A hA =>
        hX (IsUnrootedTree.two_le_card_of_mem ⟨H, hH, rfl⟩ hA)
    rw [hempty hT, hempty hT']

/-- `main:rf-fn`: for two binary trees on the same taxa, the RF error rate is the false negative
rate. -/
theorem main_rf_fn {T T' : Finset (Finset X)} (hT : IsBinaryTree T) (hT' : IsBinaryTree T') :
    rfRate T T' = fnRate T T' := by
  have hc := card_internalSides_eq hT hT'
  have hd : (internalSides T \ internalSides T').card =
      (internalSides T' \ internalSides T).card := by
    have e := card_sdiff_add_card_inter (internalSides T) (internalSides T')
    have e' := card_sdiff_add_card_inter (internalSides T') (internalSides T)
    rw [inter_comm] at e'
    omega
  unfold rfRate fnRate
  rw [hd, hc, ← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

/-- The quartet score of the tree `T` for the quartet counts `w` of the gene trees: the quartets of
the gene trees displayed by `T`, over all the quartets of the gene trees. -/
def quartetScore (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : ℝ :=
  quartetSupport w T / ∑ q, w q

/-- `main:quartet-score`: the quartet score is the MQSST objective (`quartetSupport`) normalized by
the total weight, so that for gene trees with quartets, a higher quartet score is a better solution
to MQSST. -/
theorem main_quartet_score (w : QuartetTree X → ℝ) (hw : 0 < ∑ q, w q)
    (T T' : Finset (Finset X)) :
    quartetScore w T ≤ quartetScore w T' ↔ quartetSupport w T ≤ quartetSupport w T' :=
  div_le_div_iff_of_pos_right hw

end TreeQmc
