module

public import TreeQmc.SinglyLabeled

/-!
# Case 1: two singletons in a multilabeled gene tree

Han, Molloy 2023, Methods, "Computing the bad edges given a multilabeled gene tree" and
"Normalizing quartet weights while computing the bad edges"; Supplemental Materials, Section 5.1.

With the modified binomial coefficient `g₀` (Eq. 11, `TreeQmc.g0`), whose meaning is Lemma 1
(`TreeQmc.lemma1`), the prefixes become `p₀[v] = p₀[v.parent] + g₀[v.sibling]` (Eq. 12, `p0`), and
for singletons `X, Y` with leaves `x` below `lca(x, y).left` and `y` below `lca(x, y).right`,
`B[X, Y] = g₀[lca(x, y).above] + (p₀[x] - p₀[lca(x, y).left]) + (p₀[y] - p₀[lca(x, y).right])`
(`equation12`). Lemma 2 gives the good edges from the bad ones (`lemma2`).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)

/-- `p₀[v]` (Eq. 12): the prefix of `v` for the modified binomial coefficient `g₀`,
`p₀[v] = p₀[v.parent] + g₀[v.sibling]`. -/
def p0 (t : GeneTree S) (v : List Bool) : ℝ := t.pathSum (g0 ℓ) v

/-- `p_Y[v]` (Supplement, Section 5.2): the prefix of `v` for `g_Y`,
`p_Y[v] = p_Y[v.parent] + g_Y[v.sibling]`. -/
def pY (t : GeneTree S) (Y : L) (v : List Bool) : ℝ := t.pathSum (gY ℓ Y) v

variable {ℓ} {t : GeneTree S}

/-- **Eq. 12** (`eq:12`). For singletons `X ≠ Y` labelling the leaves `x` below `lca(x, y).left`
and `y`: `B[X, Y] = A[X, Y] + L[X, Y] + R[X, Y]` with `A[X, Y] = g₀[lca(x, y).above]`,
`L[X, Y] = p₀[x] - p₀[lca(x, y).left]` and `R[X, Y] = p₀[y] - p₀[lca(x, y).right]`. The argument
of Eq. 6 with the weights `I(z) I(w)`: `B[X, Y]` is the total weight of the pairs of leaves with
distinct labels in the subtrees off the path between `x` and `y` (`bad_eq_sum_pathForest`),
regrouped into the subtree above `lca(x, y)` and those off the paths down to `x` and to `y`; the
pairs of a subtree weigh `g₀` of its leaves (Lemma 1). -/
theorem equation12 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxa : ℓ.isArt (ℓ.label x) = false) (hya : ℓ.isArt (ℓ.label y) = false)
    (hxy : x ≠ y) (hleft : x ∈ t.leafSetAt (t.lca x y ++ [false])) :
    bad ℓ t (ℓ.label x) (ℓ.label y) =
      g0 ℓ (t.leafSetAbove (t.lca x y)) +
        (p0 ℓ t (t.addrOf x) - p0 ℓ t (t.lca x y ++ [false])) +
        (p0 ℓ t (t.addrOf y) - p0 ℓ t (t.lca x y ++ [true])) := by
  obtain ⟨-, b, hxb, hyb⟩ := lca_spec ht hx hy hxy
  have hyr : y ∈ t.leafSetAt (t.lca x y ++ [true]) := by
    cases b
    · exact hyb
    · exact absurd hxb (Finset.disjoint_left.1 (disjoint_leafSetAt_children ht _) hleft)
  rw [bad_eq_sum_pathForest hℓ ht hx hy hxa hya hxy,
    sum_pathForest _ (by simp [pairWeight]) x y, p0, p0, p0, p0,
    pathSum_sub_pathSum t (g0 ℓ) ((mem_leafSetAt_iff ht).1 hleft).2,
    pathSum_sub_pathSum t (g0 ℓ) ((mem_leafSetAt_iff ht).1 hyr).2]
  simp only [lemma1 hℓ]
  ring

/-- **Lemma 2** (`supp:lem2`; main text, Eq. 15). For singletons `X ≠ Y` labelling leaves of the
multilabeled gene tree `T` with root `r`: `G[X, Y] + B[X, Y] = C(c₀[r] - 2, 2) +
(c₀[r] - 2) G₁[r] + (G₁[r]² - G₂[r]) / 2`. -/
theorem lemma2 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxa : ℓ.isArt (ℓ.label x) = false) (hya : ℓ.isArt (ℓ.label y) = false)
    (hxy : x ≠ y) :
    good ℓ t (ℓ.label x) (ℓ.label y) + bad ℓ t (ℓ.label x) (ℓ.label y) =
      ((c0 ℓ t.leafSet - 2).choose 2 : ℝ) + ((c0 ℓ t.leafSet - 2 : ℕ) : ℝ) * G1 ℓ t.leafSet +
        (G1 ℓ t.leafSet ^ 2 - G2 ℓ t.leafSet) / 2 := by
  have hxs : x ∈ t.leafSet := mem_leafSet.2 hx
  have hys : y ∈ t.leafSet := mem_leafSet.2 hy
  -- `X` and `Y` are singletons: they label only `x` and `y`, of importance 1
  have hlx : ∀ m, ℓ.label m = ℓ.label x → m = x := fun m h =>
    (hℓ.eq_of_label_eq x m hxa h.symm).symm
  have hly : ∀ m, ℓ.label m = ℓ.label y → m = y := fun m h =>
    (hℓ.eq_of_label_eq y m hya h.symm).symm
  set A := t.leafSet \ {x, y} with hA
  have hxyA : {x, y} ⊆ t.leafSet := by simp [Finset.insert_subset_iff, hxs, hys]
  -- each pair `{z, w}` with distinct labels other than `X, Y` gives exactly one of the three
  -- quartet trees with `x, y`, of weight `I(x) I(y) I(z) I(w) = I(z) I(w)`
  have key : ∀ z ∈ t.leafSet, ∀ w ∈ t.leafSet,
      ((if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ ℓ.label x ∧ ℓ.label z ≠ ℓ.label y ∧
          ℓ.label w ≠ ℓ.label x ∧ ℓ.label w ≠ ℓ.label y ∧
          (t.Displays x z y w ∨ t.Displays x w y z)
        then ℓ.imp x * ℓ.imp y * ℓ.imp z * ℓ.imp w else 0) +
        if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ ℓ.label x ∧ ℓ.label z ≠ ℓ.label y ∧
          ℓ.label w ≠ ℓ.label x ∧ ℓ.label w ≠ ℓ.label y ∧ t.Displays x y z w
        then ℓ.imp x * ℓ.imp y * ℓ.imp z * ℓ.imp w else 0) =
        if z ∈ A ∧ w ∈ A then
          (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) else 0 := by
    intro z hz w hw
    rw [hℓ.imp_eq_one x hxa, hℓ.imp_eq_one y hya, one_mul, one_mul]
    by_cases hC : ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ ℓ.label x ∧ ℓ.label z ≠ ℓ.label y ∧
        ℓ.label w ≠ ℓ.label x ∧ ℓ.label w ≠ ℓ.label y
    · obtain ⟨hzw, hzx, hzy, hwx, hwy⟩ := hC
      have hzx' : z ≠ x := fun h => hzx (h ▸ rfl)
      have hzy' : z ≠ y := fun h => hzy (h ▸ rfl)
      have hwx' : w ≠ x := fun h => hwx (h ▸ rfl)
      have hwy' : w ≠ y := fun h => hwy (h ▸ rfl)
      have hzw' : z ≠ w := fun h => hzw (h ▸ rfl)
      have hzA : z ∈ A := by simp [hA, hz, hzx', hzy']
      have hwA : w ∈ A := by simp [hA, hw, hwx', hwy']
      obtain ⟨hor, h1, h2, -⟩ := displays_trichotomy ht hx hy (mem_leafSet.1 hz)
        (mem_leafSet.1 hw) (Finset.card_four_of_ne hxy hzx'.symm hwx'.symm hzy'.symm hwy'.symm hzw')
      by_cases hd : t.Displays x y z w
      · have hd1 : ¬ t.Displays x z y w := fun h => h1 ⟨hd, h⟩
        have hd2 : ¬ t.Displays x w y z := fun h => h2 ⟨hd, h⟩
        simp [hzA, hwA, hzw, hzx, hzy, hwx, hwy, hd, hd1, hd2]
      · have hd' := hor.resolve_left hd
        simp [hzA, hwA, hzw, hzx, hzy, hwx, hwy, hd, hd']
    · rw [ite_eq_right fun h => hC ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
        ite_eq_right fun h => hC ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, add_zero]
      split_ifs with hzwA hzw
      · simp only [hA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hzwA
        exact absurd ⟨hzw, fun h => hzwA.1.2.1 (hlx z h), fun h => hzwA.1.2.2 (hly z h),
          fun h => hzwA.2.2.1 (hlx w h), fun h => hzwA.2.2.2 (hly w h)⟩ hC
      · rfl
      · rfl
  -- the counts of the species other than `x, y`: two fewer singletons, the same artificial taxa
  have hc0 : c0 ℓ A = c0 ℓ t.leafSet - 2 := by
    rw [hA, c0_sdiff ℓ hxyA]
    congr 1
    rw [c0, Finset.filter_true_of_mem, Finset.card_pair hxy]
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hxa
    · rw [Finset.mem_singleton.1 hm]
      exact hya
  have hart : artIn ℓ A = artIn ℓ t.leafSet := by
    unfold artIn
    congr 1
    ext m
    simp only [hA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    constructor
    · rintro ⟨⟨h, -⟩, ha⟩
      exact ⟨h, ha⟩
    · rintro ⟨h, ha⟩
      refine ⟨⟨h, ?_, ?_⟩, ha⟩
      · rintro rfl
        simp [hxa] at ha
      · rintro rfl
        simp [hya] at ha
  have hcnt : ∀ D ∈ artIn ℓ t.leafSet, cnt ℓ D A = cnt ℓ D t.leafSet := by
    intro D hD
    have hDa : ℓ.isArt D = true := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hD
      exact (Finset.mem_filter.1 hm).2
    unfold cnt
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [hA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    constructor
    · rintro ⟨⟨h, -⟩, hl⟩
      exact ⟨h, hl⟩
    · rintro ⟨h, hl⟩
      refine ⟨⟨h, ?_, ?_⟩, hl⟩
      · rintro rfl
        rw [hl] at hxa
        simp [hDa] at hxa
      · rintro rfl
        rw [hl] at hya
        simp [hDa] at hya
  have hG1 : G1 ℓ A = G1 ℓ t.leafSet := by
    rw [G1, G1, hart]
    exact Finset.sum_congr rfl hcnt
  have hG2 : G2 ℓ A = G2 ℓ t.leafSet := by
    rw [G2, G2, hart]
    exact Finset.sum_congr rfl fun D hD => by rw [hcnt D hD]
  unfold good bad
  rw [sum_four_collapse hxs hys, sum_four_collapse hxs hys, ← add_div]
  · simp only [← Finset.sum_add_distrib, true_and]
    rw [Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => key z hz w hw,
      sum_sum_ite_mem _ A Finset.sdiff_subset, sum_sum_label_ne, lemma1 hℓ, g0, hc0, hG1, hG2]
    ring
  all_goals
    intro m n z w h
    exact ite_eq_right fun h' => h.elim (fun hm => hm (hlx m h'.1)) (fun hn => hn (hly n h'.2.1))

end TreeQmc
