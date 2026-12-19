module

public import Phylogenetics.Tree.RobinsonFoulds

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
branch has two sides in `internalSides`. The two rates are those of lean4-phylogenetics, as real
numbers (`fnRate_eq_cast_fnRate`, `rfRate_eq_cast_nrfDistance`), and `main_rf_fn` is its
`Phylogenetics.fnRate_eq_nrfDistance`.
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

/-- The false negative rate is `Phylogenetics.fnRate` of lean4-phylogenetics, as a real number. -/
theorem fnRate_eq_cast_fnRate (T T' : Finset (Finset X)) :
    fnRate T T' = (Phylogenetics.fnRate T T' : ℝ) :=
  (cast_fnRate T T').symm

/-- The RF error rate is the normalized Robinson-Foulds distance `Phylogenetics.nrfDistance` of
lean4-phylogenetics, as a real number. -/
theorem rfRate_eq_cast_nrfDistance (T T' : Finset (Finset X)) :
    rfRate T T' = (nrfDistance T T' : ℝ) := by
  rw [cast_nrfDistance, rfRate]
  push_cast
  rfl

/-- `main:rf-fn`: for two binary trees on the same taxa, the RF error rate is the false negative
rate. -/
theorem main_rf_fn {T T' : Finset (Finset X)} (hT : IsBinaryTree T) (hT' : IsBinaryTree T') :
    rfRate T T' = fnRate T T' := by
  rw [rfRate_eq_cast_nrfDistance, fnRate_eq_cast_fnRate, fnRate_eq_nrfDistance hT hT']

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
