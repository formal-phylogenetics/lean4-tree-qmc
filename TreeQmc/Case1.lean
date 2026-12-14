module

public import TreeQmc.QuartetGraph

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

/-! ### Sums over pairs of leaves -/

/-- The ordered pairs of two elements of `A ⊆ s`. -/
private lemma c1_sum_pairs_one (s A : Finset S) (hA : A ⊆ s) (F : S → S → ℝ) :
    ∑ z ∈ s, ∑ w ∈ s, (if z ∈ A ∧ w ∈ A then F z w else 0) = ∑ z ∈ A, ∑ w ∈ A, F z w := by
  have h : ∀ z ∈ s, ∑ w ∈ s, (if z ∈ A ∧ w ∈ A then F z w else 0) =
      if z ∈ A then ∑ w ∈ A, F z w else 0 := by
    intro z _
    by_cases hz : z ∈ A
    · simp only [hz, true_and, ite_true]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA]
    · simp [hz]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_mem, Finset.inter_eq_right.2 hA]

/-- The ordered pairs of two elements of one of the disjoint sets `T i ⊆ s`. -/
private lemma c1_sum_pairs {ι : Type*} (s : Finset S) (I : Finset ι) (T : ι → Finset S)
    (hT : ∀ i ∈ I, T i ⊆ s) (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j))
    (F : S → S → ℝ) :
    ∑ z ∈ s, ∑ w ∈ s, (if ∃ i ∈ I, z ∈ T i ∧ w ∈ T i then F z w else 0) =
      ∑ i ∈ I, ∑ z ∈ T i, ∑ w ∈ T i, F z w := by
  have h : ∀ z w, (if ∃ i ∈ I, z ∈ T i ∧ w ∈ T i then F z w else 0) =
      ∑ i ∈ I, if z ∈ T i ∧ w ∈ T i then F z w else 0 := by
    intro z w
    split_ifs with hzw
    · obtain ⟨i, hi, hzi, hwi⟩ := hzw
      rw [Finset.sum_eq_single i (fun j hj hji => ite_eq_right fun hj' =>
        Finset.disjoint_left.1 (hd j hj i hi hji) hj'.1 hzi) (fun h => absurd hi h),
        ite_eq_left ⟨hzi, hwi⟩]
    · exact (Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hzw ⟨i, hi, h⟩).symm
  rw [Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => h z w]
  calc _ = ∑ z ∈ s, ∑ i ∈ I, ∑ w ∈ s, (if z ∈ T i ∧ w ∈ T i then F z w else 0) :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ z ∈ s, ∑ w ∈ s, (if z ∈ T i ∧ w ∈ T i then F z w else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i hi => c1_sum_pairs_one s (T i) (hT i hi) F

omit [DecidableEq S] in
/-- A sum over four leaves whose terms vanish unless the first two are `x` and `y`. -/
private lemma c1_sum_collapse {s : Finset S} {x y : S} (hx : x ∈ s) (hy : y ∈ s)
    (f : S → S → S → S → ℝ) (hf : ∀ m n z w, (m ≠ x ∨ n ≠ y) → f m n z w = 0) :
    ∑ m ∈ s, ∑ n ∈ s, ∑ z ∈ s, ∑ w ∈ s, f m n z w = ∑ z ∈ s, ∑ w ∈ s, f x y z w := by
  rw [Finset.sum_eq_single x (fun m _ hm => Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero
      fun z _ => Finset.sum_eq_zero fun w _ => hf m n z w (Or.inl hm)) (fun h => absurd hx h),
    Finset.sum_eq_single y (fun n _ hn => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero
      fun w _ => hf x n z w (Or.inr hn)) (fun h => absurd hy h)]

/-- An indicator of a condition that holds in exactly one of three exclusive cases. -/
private lemma c1_ite_three {P Q R₁ R₂ R₃ : Prop} [Decidable P] [Decidable Q] [Decidable R₁]
    [Decidable R₂] [Decidable R₃] (c : ℝ) (h : P ↔ Q ∧ (R₁ ∨ R₂ ∨ R₃)) (h₁₂ : ¬ (R₁ ∧ R₂))
    (h₁₃ : ¬ (R₁ ∧ R₃)) (h₂₃ : ¬ (R₂ ∧ R₃)) :
    (if P then c else 0) = (if R₁ then (if Q then c else 0) else 0) +
      (if R₂ then (if Q then c else 0) else 0) + (if R₃ then (if Q then c else 0) else 0) := by
  by_cases hQ : Q <;> by_cases h1 : R₁ <;> by_cases h2 : R₂ <;> by_cases h3 : R₃ <;> simp_all

/-- The pairs of species of `A` with distinct labels, counted in both orders: `2 g₀[A]`
(Lemma 1). -/
private lemma c1_sum_label_ne (hℓ : ℓ.IsValid) (A : Finset S) :
    ∑ z ∈ A, ∑ w ∈ A, (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) = 2 * g0 ℓ A := by
  rw [← lemma1 hℓ A, pairWeight]
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  ring

/-! ### The path through the lowest common ancestor -/

/-- With `x` below the left child of `lca(x, y)` and `y` below the right one: the leaves above
`lca(x, y)` are below neither child, and those of the subtrees off the path from `lca(x, y)` down
to `x` (or `y`) are below its left (or right) child; none of them is `x` or `y`. -/
private lemma c1_region_facts (ht : t.leaves.Nodup) {x y : S}
    (hleft : x ∈ t.leafSetAt (t.lca x y ++ [false]))
    (hyr : y ∈ t.leafSetAt (t.lca x y ++ [true])) {z : S} :
    (z ∈ t.leafSetAbove (t.lca x y) → z ∉ t.leafSetAt (t.lca x y ++ [false]) ∧
        z ∉ t.leafSetAt (t.lca x y ++ [true]) ∧ z ≠ x ∧ z ≠ y) ∧
      (∀ u ∈ offPath (t.lca x y ++ [false]) (t.addrOf x), z ∈ t.leafSetAt u →
        z ∈ t.leafSetAt (t.lca x y ++ [false]) ∧ z ≠ x ∧ z ≠ y) ∧
      (∀ u ∈ offPath (t.lca x y ++ [true]) (t.addrOf y), z ∈ t.leafSetAt u →
        z ∈ t.leafSetAt (t.lca x y ++ [true]) ∧ z ≠ x ∧ z ≠ y) := by
  have hd := disjoint_leafSetAt_children ht (t.lca x y)
  have hsub : ∀ c : Bool, t.leafSetAt (t.lca x y ++ [c]) ⊆ t.leafSetAt (t.lca x y) :=
    fun c => fdn_leafSetAt_subset_of_prefix t (List.prefix_append _ _)
  refine ⟨fun hz => ?_, fun u hu hz => ?_, fun u hu hz => ?_⟩
  · have hzv : z ∉ t.leafSetAt (t.lca x y) := (Finset.mem_sdiff.1 hz).2
    exact ⟨fun h => hzv (hsub _ h), fun h => hzv (hsub _ h),
      fun h => hzv (h ▸ hsub _ hleft), fun h => hzv (h ▸ hsub _ hyr)⟩
  · obtain ⟨hs, hxu⟩ := leafSetAt_offPath_subset ht hleft hu
    exact ⟨hs hz, fun h => hxu (h ▸ hz), fun h => Finset.disjoint_left.1 hd (hs hz) (h ▸ hyr)⟩
  · obtain ⟨hs, hyu⟩ := leafSetAt_offPath_subset ht hyr hu
    exact ⟨hs hz, fun h => Finset.disjoint_left.1 hd (h ▸ hleft) (hs hz), fun h => hyu (h ▸ hz)⟩

/-- `main:path` in its rooted form (`displays_iff_of_lca` at `lca(x, y)`): for two distinct leaves
`z, w` other than `x, y`, the tree displays `x, y | z, w` exactly when `z, w` are both above
`lca(x, y)`, or both in one subtree off the path from `lca(x, y)` down to `x`, or down to `y`. -/
private lemma c1_rooted_iff (ht : t.leaves.Nodup) {x y : S}
    (hleft : x ∈ t.leafSetAt (t.lca x y ++ [false]))
    (hyr : y ∈ t.leafSetAt (t.lca x y ++ [true])) {z w : S} (hz : z ∈ t.leaves)
    (hw : w ∈ t.leaves) (hzw : z ≠ w) :
    (z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ t.Displays x y z w) ↔
      (z ∈ t.leafSetAbove (t.lca x y) ∧ w ∈ t.leafSetAbove (t.lca x y)) ∨
        (∃ u ∈ offPath (t.lca x y ++ [false]) (t.addrOf x),
          z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u) ∨
        (∃ u ∈ offPath (t.lca x y ++ [true]) (t.addrOf y),
          z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u) := by
  have hR := fun {a : S} => c1_region_facts ht hleft hyr (z := a)
  constructor
  · rintro ⟨hzx, hzy, hwx, hwy, hd⟩
    exact (displays_iff_of_lca ht hleft hyr hz hw hzx hzy hwx hwy hzw).1 hd
  · intro h
    have hne : (z ≠ x ∧ z ≠ y) ∧ w ≠ x ∧ w ≠ y := by
      rcases h with ⟨h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩
      · exact ⟨(hR.1 h1).2.2, (hR.1 h2).2.2⟩
      · exact ⟨(hR.2.1 u hu h1).2, (hR.2.1 u hu h2).2⟩
      · exact ⟨(hR.2.2 u hu h1).2, (hR.2.2 u hu h2).2⟩
    exact ⟨hne.1.1, hne.1.2, hne.2.1, hne.2.2,
      (displays_iff_of_lca ht hleft hyr hz hw hne.1.1 hne.1.2 hne.2.1 hne.2.2 hzw).2 h⟩

/-- Four distinct elements. -/
private lemma c1_card_four {a b c e : S} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e) : ({a, b, c, e} : Finset S).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, hae]),
    Finset.card_insert_of_notMem (by simp [hbc, hbe]), Finset.card_pair hce]

/-- **Eq. 12** (`eq:12`). For singletons `X ≠ Y` labelling the leaves `x` below `lca(x, y).left`
and `y`: `B[X, Y] = A[X, Y] + L[X, Y] + R[X, Y]` with `A[X, Y] = g₀[lca(x, y).above]`,
`L[X, Y] = p₀[x] - p₀[lca(x, y).left]` and `R[X, Y] = p₀[y] - p₀[lca(x, y).right]`. -/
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
  have hxs : x ∈ t.leafSet := mem_leafSet.2 hx
  have hys : y ∈ t.leafSet := mem_leafSet.2 hy
  -- `X` and `Y` are singletons: they label only `x` and `y`, of importance 1
  have hlx : ∀ m, ℓ.label m = ℓ.label x → m = x := fun m h =>
    (hℓ.eq_of_label_eq x m hxa h.symm).symm
  have hly : ∀ m, ℓ.label m = ℓ.label y → m = y := fun m h =>
    (hℓ.eq_of_label_eq y m hya h.symm).symm
  have hR := fun {a : S} => c1_region_facts ht hleft hyr (z := a)
  have hd := disjoint_leafSetAt_children ht (t.lca x y)
  -- the pairs `{z, w}` with distinct labels other than `X, Y`: above `lca(x, y)` (`A`), in a
  -- subtree off the path to `x` (`L`) or in a subtree off the path to `y` (`R`)
  have key : ∀ z ∈ t.leafSet, ∀ w ∈ t.leafSet,
      (if ℓ.label x = ℓ.label x ∧ ℓ.label y = ℓ.label y ∧ ℓ.label z ≠ ℓ.label w ∧
          ℓ.label z ≠ ℓ.label x ∧ ℓ.label z ≠ ℓ.label y ∧ ℓ.label w ≠ ℓ.label x ∧
          ℓ.label w ≠ ℓ.label y ∧ t.Displays x y z w
        then ℓ.imp x * ℓ.imp y * ℓ.imp z * ℓ.imp w else 0) =
        (if z ∈ t.leafSetAbove (t.lca x y) ∧ w ∈ t.leafSetAbove (t.lca x y) then
          (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) else 0) +
        (if ∃ u ∈ offPath (t.lca x y ++ [false]) (t.addrOf x),
            z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u then
          (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) else 0) +
        (if ∃ u ∈ offPath (t.lca x y ++ [true]) (t.addrOf y),
            z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u then
          (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) else 0) := by
    intro z hz w hw
    rw [hℓ.imp_eq_one x hxa, hℓ.imp_eq_one y hya, one_mul, one_mul]
    refine c1_ite_three _ ?_ ?_ ?_ ?_
    · by_cases hzw : ℓ.label z = ℓ.label w
      · simp [hzw]
      · have hzw' : z ≠ w := fun h => hzw (h ▸ rfl)
        have hiff := c1_rooted_iff ht hleft hyr (mem_leafSet.1 hz) (mem_leafSet.1 hw) hzw'
        constructor
        · rintro ⟨-, -, -, hzx, hzy, hwx, hwy, hd⟩
          exact ⟨hzw, hiff.1 ⟨fun h => hzx (h ▸ rfl), fun h => hzy (h ▸ rfl),
            fun h => hwx (h ▸ rfl), fun h => hwy (h ▸ rfl), hd⟩⟩
        · rintro ⟨-, h⟩
          obtain ⟨hzx, hzy, hwx, hwy, hd⟩ := hiff.2 h
          exact ⟨rfl, rfl, hzw, fun h => hzx (hlx z h), fun h => hzy (hly z h),
            fun h => hwx (hlx w h), fun h => hwy (hly w h), hd⟩
    · rintro ⟨⟨h1, -⟩, u, hu, h2, -⟩
      exact (hR.1 h1).1 (hR.2.1 u hu h2).1
    · rintro ⟨⟨h1, -⟩, u, hu, h2, -⟩
      exact (hR.1 h1).2.1 (hR.2.2 u hu h2).1
    · rintro ⟨⟨u, hu, h1, -⟩, u', hu', h2, -⟩
      exact Finset.disjoint_left.1 hd (hR.2.1 u hu h1).1 (hR.2.2 u' hu' h2).1
  -- the subtrees off a path: `L[X, Y]` and `R[X, Y]` from the prefixes `p₀`
  have hpairs : ∀ (c : Bool) {m : S}, m ∈ t.leafSetAt (t.lca x y ++ [c]) →
      ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
        (if ∃ u ∈ offPath (t.lca x y ++ [c]) (t.addrOf m), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u
          then (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) else 0) =
        2 * (p0 ℓ t (t.addrOf m) - p0 ℓ t (t.lca x y ++ [c])) := by
    intro c m hm
    rw [c1_sum_pairs _ _ t.leafSetAt (fun u _ => leafSetAt_subset t u)
      (fun u hu u' hu' huu' => disjoint_leafSetAt_offPath ht hu hu' huu'), p0, p0,
      pathSum_sub_pathSum t (g0 ℓ) ((mem_leafSetAt_iff ht).1 hm).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => c1_sum_label_ne hℓ _
  unfold bad
  rw [c1_sum_collapse hxs hys]
  · rw [Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => key z hz w hw]
    simp only [Finset.sum_add_distrib]
    rw [c1_sum_pairs_one _ (t.leafSetAbove (t.lca x y)) Finset.sdiff_subset, c1_sum_label_ne hℓ,
      hpairs false hleft, hpairs true hyr]
    ring
  · intro m n z w h
    exact ite_eq_right fun h' => h.elim (fun hm => hm (hlx m h'.1)) (fun hn => hn (hly n h'.2.1))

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
        (mem_leafSet.1 hw) (c1_card_four hxy hzx'.symm hwx'.symm hzy'.symm hwy'.symm hzw')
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
  rw [c1_sum_collapse hxs hys, c1_sum_collapse hxs hys, ← add_div]
  · simp only [← Finset.sum_add_distrib, true_and]
    rw [Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => key z hz w hw,
      c1_sum_pairs_one _ A Finset.sdiff_subset, c1_sum_label_ne hℓ, g0, hc0, hG1, hG2]
    ring
  all_goals
    intro m n z w h
    exact ite_eq_right fun h' => h.elim (fun hm => hm (hlx m h'.1)) (fun hn => hn (hly n h'.2.1))

end TreeQmc
