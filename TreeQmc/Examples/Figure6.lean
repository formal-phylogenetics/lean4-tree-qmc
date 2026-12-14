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
  `B[0, 17] = 16` (Eq. 6)" (`fig6_eq6`).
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
  decide

/-- `fig6:sum`: "the number of bad edges can be computed as `C(3,2) + C(3,2) + C(2,2) + C(4,2) +
C(3,2) + C(1,2) = 16`". -/
theorem fig6_bad :
    bad (Labelling.trivial (Fin 18)) fig6Tree 0 17 =
      ((Nat.choose 3 2 + Nat.choose 3 2 + Nat.choose 2 2 + Nat.choose 4 2 + Nat.choose 3 2 +
        Nat.choose 1 2 : ℕ) : ℝ) ∧
    bad (Labelling.trivial (Fin 18)) fig6Tree 0 17 = 16 := by
  have h := main_bad_sum (t := fig6Tree) (x := 0) (y := 17) (by decide) (by decide) (by decide)
    (by decide)
  rw [fig6_forest] at h
  have hc : (([{1, 2, 3}, {4, 5, 6}, {7, 8}, {9, 10, 11, 12}, {13, 14, 15}, {16}] :
      List (Finset (Fin 18))).map fun F => F.card.choose 2) =
      [Nat.choose 3 2, Nat.choose 3 2, Nat.choose 2 2, Nat.choose 4 2, Nat.choose 3 2,
        Nat.choose 1 2] := by decide
  have h' : bad (Labelling.trivial (Fin 18)) fig6Tree 0 17 =
      ((Nat.choose 3 2 + Nat.choose 3 2 + Nat.choose 2 2 + Nat.choose 4 2 + Nat.choose 3 2 +
        Nat.choose 1 2 : ℕ) : ℝ) := by
    rw [h, show (fun F : Finset (Fin 18) => ((F.card.choose 2 : ℕ) : ℝ)) =
      (Nat.cast ∘ fun F : Finset (Fin 18) => F.card.choose 2) from rfl, ← List.map_map, hc,
      ← Nat.cast_list_sum]
    congr 1
  refine ⟨h', ?_⟩
  rw [h']
  norm_num [Nat.choose]

/-- `p[v]` on `fig6Tree` as a number of pairs. -/
private lemma ex_prefixCount_eq (v : List Bool) (k : ℕ)
    (h : ∑ i ∈ range v.length, (fig6Tree.leafSetAt (offChild v i)).card.choose 2 = k) :
    prefixCount fig6Tree v = k := by
  rw [prefixCount, pathSum, ← h, Nat.cast_sum]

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
  refine ⟨by decide, by decide, ?_⟩
  rw [ex_prefixCount_eq (fig6Tree.addrOf 0) 19 (by decide),
    ex_prefixCount_eq (fig6Tree.lca 0 17 ++ [false]) 12 (by decide),
    ex_prefixCount_eq (fig6Tree.addrOf 17) 41 (by decide),
    ex_prefixCount_eq (fig6Tree.lca 0 17 ++ [true]) 38 (by decide)]
  norm_num

/-- `fig6:alr`: "Putting this all together gives `B[0, 17] = 16` (Eq. 6)": by Eq. 6,
`B[0, 17] = A[0, 17] + L[0, 17] + R[0, 17] = 6 + 7 + 3`. -/
theorem fig6_eq6 : bad (Labelling.trivial (Fin 18)) fig6Tree 0 17 = 6 + 7 + 3 := by
  obtain ⟨hleft, hA, hL, hR⟩ := fig6_ALR
  rw [equation6 (by decide) (by decide) (by decide) (by decide) hleft, hL, hR]
  norm_num [hA]

/-- The labels of the example of the Methods: the leaves `4` and `5` relabelled by an artificial
taxon `M` (here `none`), every other species its own label, every importance value 1. -/
def fig6MLabelling : Labelling (Fin 18) (Option (Fin 18)) :=
  ⟨fun x => if x = 4 ∨ x = 5 then none else some x, fun D => D.isNone, fun _ => 1⟩

section Counts

variable {S L : Type*} [DecidableEq L] (ℓ : Labelling S L)

/-- The number of species of `s` labelled `D`. -/
private def ex_cN (D : L) (s : Finset S) : ℕ := (s.filter fun m => ℓ.label m = D).card

/-- `G₁` as a number of species. -/
private def ex_G1N (s : Finset S) : ℕ := ∑ D ∈ artIn ℓ s, ex_cN ℓ D s

/-- `G₂` as a sum of squared numbers of species. -/
private def ex_G2N (s : Finset S) : ℕ := ∑ D ∈ artIn ℓ s, ex_cN ℓ D s * ex_cN ℓ D s

/-- `2 g₀`, an integer. -/
private def ex_g0Z (s : Finset S) : ℤ :=
  2 * ((c0 ℓ s).choose 2 : ℕ) + 2 * (c0 ℓ s : ℤ) * ex_G1N ℓ s + (ex_G1N ℓ s : ℤ) * ex_G1N ℓ s -
    ex_G2N ℓ s

variable {ℓ}

/-- With every importance value 1, `c_D` counts the species labelled `D`. -/
private lemma ex_cnt_eq (h1 : ∀ m, ℓ.imp m = 1) (D : L) (s : Finset S) :
    cnt ℓ D s = ex_cN ℓ D s := by
  simp [cnt, ex_cN, h1]

private lemma ex_G1_eq (h1 : ∀ m, ℓ.imp m = 1) (s : Finset S) : G1 ℓ s = ex_G1N ℓ s := by
  simp [G1, ex_G1N, ex_cnt_eq h1]

private lemma ex_G2_eq (h1 : ∀ m, ℓ.imp m = 1) (s : Finset S) : G2 ℓ s = ex_G2N ℓ s := by
  simp [G2, ex_G2N, ex_cnt_eq h1, sq]

private lemma ex_g0_eq (h1 : ∀ m, ℓ.imp m = 1) (s : Finset S) : g0 ℓ s = ex_g0Z ℓ s / 2 := by
  simp only [g0, ex_g0Z, ex_G1_eq h1, ex_G2_eq h1]
  push_cast
  ring

private lemma ex_p0_eq [DecidableEq S] (h1 : ∀ m, ℓ.imp m = 1) (t : GeneTree S) (v : List Bool) :
    p0 ℓ t v = ((∑ i ∈ range v.length, ex_g0Z ℓ (t.leafSetAt (offChild v i)) : ℤ) : ℝ) / 2 := by
  simp only [p0, pathSum, ex_g0_eq h1, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]

end Counts

private lemma ex_of_half {z : ℤ} {r : ℝ} (k : ℤ) (hz : z = k) (hr : (k : ℝ) = 2 * r) :
    (z : ℝ) / 2 = r := by
  rw [hz, hr]
  ring

private lemma ex_imp_one : ∀ m, fig6MLabelling.imp m = 1 := fun _ => rfl

/-- The labelling with `4, 5` relabelled by `M` is valid: every other label is the label of one
species. -/
private lemma ex_valid : fig6MLabelling.IsValid := ⟨by decide, fun _ _ => rfl⟩

/-- `main:multilabel-example`: with `4` and `5` relabelled by `M`, the pairs of distinct labels below
the root of the subtree on `4, 5, 6` are the two `{4, 6}`, `{5, 6}` (`g₀ = 2`, where the singly labeled
count is `C(3, 2) = 3`), and `B[0, 17] = 15`: the quartet `0, 17 | 4, 5` is not counted. -/
theorem main_multilabel_example :
    g0 fig6MLabelling {4, 5, 6} = 2 ∧ pairWeight fig6MLabelling ∅ {4, 5, 6} = 2 ∧
      bad fig6MLabelling fig6Tree (some 0) (some 17) = 15 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex_g0_eq ex_imp_one]
    exact ex_of_half 4 (by decide) (by norm_num)
  · norm_num +decide [pairWeight, fig6MLabelling, Finset.sum_insert]
  · -- Eq. 12 with `x = 0`, `y = 17`: `g₀[lca.above] = 6`, `p₀[0] - p₀[lca.left] = 18 - 12`,
    -- `p₀[17] - p₀[lca.right] = 40 - 37`.
    have h := equation12 ex_valid (t := fig6Tree) (x := 0) (y := 17) (by decide) (by decide)
      (by decide) rfl rfl (by decide) (by decide)
    rw [show fig6MLabelling.label 0 = some 0 from rfl,
      show fig6MLabelling.label 17 = some 17 from rfl] at h
    rw [h, ex_g0_eq ex_imp_one, ex_p0_eq ex_imp_one, ex_p0_eq ex_imp_one, ex_p0_eq ex_imp_one,
      ex_p0_eq ex_imp_one,
      ex_of_half 12 (by decide) (by norm_num : ((12 : ℤ) : ℝ) = 2 * 6),
      ex_of_half 36 (by decide) (by norm_num : ((36 : ℤ) : ℝ) = 2 * 18),
      ex_of_half 24 (by decide) (by norm_num : ((24 : ℤ) : ℝ) = 2 * 12),
      ex_of_half 80 (by decide) (by norm_num : ((80 : ℤ) : ℝ) = 2 * 40),
      ex_of_half 74 (by decide) (by norm_num : ((74 : ℤ) : ℝ) = 2 * 37)]
    norm_num

end TreeQmc
