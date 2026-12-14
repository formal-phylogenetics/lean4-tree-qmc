module

public import TreeQmc.Defs
public import Mathlib.Tactic.NormNum

/-!
# Nonuniform normalization: importance values from the divide phase (Eq. 5)

Han, Molloy 2023, Methods, "TREE-QMC: quartet weight normalization": "artificial taxon `Z` represents
species `Z = {0, 6, 7, 9}` but species 0 and 9 were previously labeled by artificial taxon `X`. This
relationship can be represented as the rooted 'phylogenetic' tree `T_Z` given by Newick string:
`(6, 7, (0, 9)X)Z`. We use `T_Z` to assign importance values to all species `z ∈ Z`, specifically

  `I(z) = ∏_{v ∈ path(T_Z, z)} 1 / outdegree(v)`,     (5)

where `path(T_Z, z)` contains the vertices on the path in `T_Z` from the root to the leaf labeled `z`,
excluding the leaf. [...] By construction, `∑_{z ∈ Z} I(z) = 1`."

* `RTree` (in `TreeQmc.Defs`): rooted trees whose vertices may have any number of children, with
  species at the leaves; `RTree.WellFormed`: every internal vertex has a child;
  `RTree.outdegrees T z`: the out-degrees of the vertices of `path(T, z)`, from the root down;
  `RTree.importance`: Eq. 5.
* `RTree.sum_importance` (`main:eq5-sum`): the importance values of the leaves sum to 1.
* `main_eq5_example`: `I(6) = I(7) = 1/3` and `I(0) = I(9) = 1/6` for `(6, 7, (0, 9)X)Z`.
-/

@[expose] public noncomputable section

namespace TreeQmc

namespace RTree

variable {S : Type*} [DecidableEq S]

/-- `main:eq5-sum`: "By construction, `∑_{z ∈ Z} I(z) = 1`", for a tree with distinct leaf labels in
which every internal vertex has a child. -/
theorem sum_importance {T : RTree S} (hT : T.WellFormed) (hnd : T.leaves.Nodup) :
    (T.leaves.map T.importance).sum = 1 := by
  sorry

end RTree

/-- `main:eq5-example`: "Continuing the example, `I(6) = I(7) = 1/3` and `I(0) = I(9) = 1/3 · 1/2 =
1/6`." -/
theorem main_eq5_example :
    exampleTZ.importance 6 = 1 / 3 ∧ exampleTZ.importance 7 = 1 / 3 ∧
      exampleTZ.importance 0 = 1 / 6 ∧ exampleTZ.importance 9 = 1 / 6 := by
  sorry

end TreeQmc
