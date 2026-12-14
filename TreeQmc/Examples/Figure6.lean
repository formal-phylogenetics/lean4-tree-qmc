module

public import TreeQmc.SinglyLabeled
public import TreeQmc.Case1

/-!
# Fig. 6: the bad edge between 0 and 17

Han, Molloy 2023, Fig. 6 and its caption. The tree of panel A, on the species `0, …, 17`: on the
path from `0` to `17` hang, in order, the subtrees `((1, 2), 3)`, `((4, 5), 6)`, `(7, 8)`,
`((9, 10), (11, 12))`, `(13, (14, 15))` and `16`. Panels B and C root it inside the subtree on
`9, 10, 11, 12`, above `lca(0, 17)`, with `0` in its left subtree (`fig6Tree`).

* `fig6_forest`: "The deletion of the path produces six rooted subtrees";
  `fig6_bad`: `B[0, 17] = C(3,2) + C(3,2) + C(2,2) + C(4,2) + C(3,2) + C(1,2) = 16`.
* `fig6_ALR`: `A[0, 17] = 6` (Eq. 8), `L[0, 17] = p[0] - p[lca(0, 17).left] = 7` (Eq. 9),
  `R[0, 17] = p[17] - p[lca(0, 17).right] = 3` (Eq. 10), "Putting this all together gives
  `B[0, 17] = 16` (Eq. 6)".
* `main_multilabel_example`: "if leaves 4 and 5 are both relabeled by artificial taxon `M`, the
  quartet on `0, 17|4, 5` corresponds to quartet `0, 17|M, M` [which] has no topological information
  and should not be counted. The other quartets `0, 17|4, 6` and `0, 17|5, 6` correspond to
  `0, 17|M, 6` and thus should be counted": the subtree on `4, 5, 6` then gives `g₀ = 2` pairs instead
  of `C(3, 2) = 3`, and `B[0, 17] = 15`.
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

/-- The tree of Fig. 6, rooted as in panels B and C. -/
def fig6Tree : GeneTree (Fin 18) :=
  .node
    (.node (.node (.leaf 9) (.leaf 10))
      (.node
        (.node
          (.node (.node (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3)) (.leaf 0))
            (.node (.node (.leaf 4) (.leaf 5)) (.leaf 6)))
          (.node (.leaf 7) (.leaf 8)))
        (.node (.node (.leaf 13) (.node (.leaf 14) (.leaf 15))) (.node (.leaf 16) (.leaf 17)))))
    (.node (.leaf 11) (.leaf 12))

/-- `fig6:sum`: the deletion of the path between `0` and `17` produces six subtrees, with leaves
`{1, 2, 3}`, `{4, 5, 6}`, `{7, 8}`, `{9, 10, 11, 12}`, `{13, 14, 15}`, `{16}` in order. -/
theorem fig6_forest :
    fig6Tree.pathForest 0 17 =
      [{1, 2, 3}, {4, 5, 6}, {7, 8}, {9, 10, 11, 12}, {13, 14, 15}, {16}] := by
  sorry

/-- `fig6:sum`: "the number of bad edges can be computed as `C(3,2) + C(3,2) + C(2,2) + C(4,2) +
C(3,2) + C(1,2) = 16`". -/
theorem fig6_bad :
    bad (Labelling.trivial (Fin 18)) fig6Tree 0 17 =
      ((Nat.choose 3 2 + Nat.choose 3 2 + Nat.choose 2 2 + Nat.choose 4 2 + Nat.choose 3 2 +
        Nat.choose 1 2 : ℕ) : ℝ) ∧
    bad (Labelling.trivial (Fin 18)) fig6Tree 0 17 = 16 := by
  sorry

/-- `fig6:alr`: the rooted computation of panels B and C: `0` is below the left child of
`lca(0, 17)`, `A[0, 17] = C(n - c[lca(0, 17)], 2) = 6`, `L[0, 17] = p[0] - p[lca(0, 17).left] = 7`
and `R[0, 17] = p[17] - p[lca(0, 17).right] = 3`. -/
theorem fig6_ALR :
    (0 : Fin 18) ∈ fig6Tree.leafSetAt (fig6Tree.lca 0 17 ++ [false]) ∧
      ((fig6Tree.leafSet.card - leafCount fig6Tree (fig6Tree.lca 0 17)).choose 2 : ℕ) = 6 ∧
      prefixCount fig6Tree (fig6Tree.addrOf 0) -
          prefixCount fig6Tree (fig6Tree.lca 0 17 ++ [false]) = 7 ∧
      prefixCount fig6Tree (fig6Tree.addrOf 17) -
          prefixCount fig6Tree (fig6Tree.lca 0 17 ++ [true]) = 3 := by
  sorry

/-- The labels of the example of the Methods: the leaves `4` and `5` relabelled by an artificial
taxon `M` (here `none`), every other species its own label, every importance value 1. -/
def fig6MLabelling : Labelling (Fin 18) (Option (Fin 18)) :=
  ⟨fun x => if x = 4 ∨ x = 5 then none else some x, fun D => D.isNone, fun _ => 1⟩

/-- `main:multilabel-example`: with `4` and `5` relabelled by `M`, the pairs of distinct labels below
the root of the subtree on `4, 5, 6` are the two `{4, 6}`, `{5, 6}` (`g₀ = 2`, where the singly labeled
count is `C(3, 2) = 3`), and `B[0, 17] = 15`: the quartet `0, 17 | 4, 5` is not counted. -/
theorem main_multilabel_example :
    g0 fig6MLabelling {4, 5, 6} = 2 ∧ pairWeight fig6MLabelling ∅ {4, 5, 6} = 2 ∧
      bad fig6MLabelling fig6Tree (some 0) (some 17) = 15 := by
  sorry

end TreeQmc
