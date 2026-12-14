module

public import TreeQmc.Case1
import Mathlib.Algebra.BigOperators.Field

/-!
# The bad and good edges, vertex by vertex (Supplemental Materials, Sections 5.2, 5.3 and 5.6)

For taxa `X ≠ Y` (singletons or artificial taxa), the quartets `m, n | z, w` with `X, Y` siblings
are counted at the lowest common ancestor `v` of `m` and `n`:

* `Bv ℓ t v X Y` (`B_v[X, Y]`): those with `m` labelled `X` below `v.left` and `n` labelled `Y`
  below `v.right`; `Av`, `Lv`, `Rv`: those among them with `z, w` above `v`, both below `v.left`,
  both below `v.right` (Lemma 4).
* `supp_equation3`: `B[X, Y] = B[Y, X] = ∑_{v ∈ V(T)} (B_v[X, Y] + B_v[Y, X])` (Eq. 3).
* `Bv_eq`: `B_v = A_v + L_v + R_v`, the step of the proof of Lemma 5 that the other placements of
  `z, w` give no quartet with `X, Y` siblings; `lemma5`.
* `supp_case2_zero`: for a singleton `X`, `B_v[X, Y] = B_v[Y, X] = 0` off the path from its leaf to
  the root.
* `fY0` (`f_{Y,0}[u]`, the triplets `((W, Z), Y)` below `u`) and `fYX` (`f_{Y,X}[u]`, those with
  `W, Z ≠ X`), as the proof of Lemma 4 writes them, with their recurrences (Eqs. 8 and 9,
  `supp_equation8`, `supp_equation9`).
* `lemma4_R`, `lemma4_L`, `lemma4_A`: **Lemma 4** (Eqs. 14-16).
* `lemma6`: **Lemma 6** (Eq. 17), with the variants for singletons.

Lemma 4 as printed has misprints, read here as intended (docs/TreeQmc/REPORT.md, E6): Eq. 15
attaches its two middle cases to the opposite conditions; Eq. 16 has `c_Y[v.left]` and
`c_X[v.right]` in its middle cases where `c_Y[v.right]` and `c_X[v.left]` are meant; the last line
of the proof of Eq. 14 has `f_{Y,X}[v.left]` where Eq. 14 has `f_{Y,X}[v.right]`.
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)

/-- The total weight `I(m) I(n) I(z) I(w)` of the quartets `m, n | z, w` displayed by `t` with `m`
labelled `X` below `v.left`, `n` labelled `Y` below `v.right`, and `z, w` in `Z` labelled by two
distinct labels other than `X, Y`. -/
def quartetsAt (t : GeneTree S) (v : List Bool) (Z : Finset S) (X Y : L) : ℝ :=
  (∑ m ∈ t.leafSetAt (v ++ [false]), ∑ n ∈ t.leafSetAt (v ++ [true]), ∑ z ∈ Z, ∑ w ∈ Z,
    if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
        ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ t.Displays m n z w
      then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0) / 2

/-- `B_v[X, Y]`: the quartets with `X, Y` siblings, `X` labelling a leaf below `v.left` and `Y` one
below `v.right`. -/
def Bv (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ := quartetsAt ℓ t v t.leafSet X Y

/-- `A_v[X, Y]`: those of `B_v[X, Y]` with `z, w` above `v`. -/
def Av (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ :=
  quartetsAt ℓ t v (t.leafSetAbove v) X Y

/-- `L_v[X, Y]`: those of `B_v[X, Y]` with `z, w` below `v.left`. -/
def Lv (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ :=
  quartetsAt ℓ t v (t.leafSetAt (v ++ [false])) X Y

/-- `R_v[X, Y]`: those of `B_v[X, Y]` with `z, w` below `v.right`. -/
def Rv (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ :=
  quartetsAt ℓ t v (t.leafSetAt (v ++ [true])) X Y

/-- `f_{Y,0}[u]` (Supplement, Eq. 7 and the proof of Lemma 4): the triplets `((W, Z), Y)` below
`u`, `∑_{n ∈ L(u) : N = Y} I(n) ∑_{u' ∈ P(u, n)} g_Y[u']`. -/
def fY0 (t : GeneTree S) (Y : L) (u : List Bool) : ℝ :=
  ∑ n ∈ t.leafSetAt u with ℓ.label n = Y,
    ℓ.imp n * ∑ u' ∈ offPath u (t.addrOf n), gY ℓ Y (t.leafSetAt u')

/-- `f_{Y,X}[u]` (Supplement, Eq. 9 and the proof of Lemma 4): the triplets `((W, Z), Y)` below `u`
with `W, Z ≠ X`, `∑_{n ∈ L(u) : N = Y} I(n) ∑_{u' ∈ P(u, n)} g_{X,Y}[u']`. -/
def fYX (t : GeneTree S) (Y X : L) (u : List Bool) : ℝ :=
  ∑ n ∈ t.leafSetAt u with ℓ.label n = Y,
    ℓ.imp n * ∑ u' ∈ offPath u (t.addrOf n), gXY ℓ X Y (t.leafSetAt u')

/-- The weight `I(m) I(n) I(z) I(w)` that the quartet `m, n | z, w` adds to `B[X, Y]`. -/
private def cor_q (t : GeneTree S) (X Y : L) (m n z w : S) : ℝ :=
  if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
      ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ t.Displays m n z w
    then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0

/-- `∑_{z, w ∈ Z : Z ≠ W ≠ X ≠ Y, q(m, n, z, w) = m, n | z, w} I(z) I(w)`, for the leaves `m`
labelled `X` and `n` labelled `Y`. -/
private def cor_inner (t : GeneTree S) (X Y : L) (m n : S) (Z : Finset S) : ℝ :=
  ∑ z ∈ Z, ∑ w ∈ Z, if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
    ℓ.label w ∉ ({X, Y} : Finset L) ∧ t.Displays m n z w then ℓ.imp z * ℓ.imp w else 0

/-- `∑_{n ∈ L(u) : N = Y} I(n) ∑_{u' ∈ P(u, n)} g[u']`, for a function `g` of the leaf sets:
`f_{Y,0}` for `g = g_Y` and `f_{Y,X}` for `g = g_{X,Y}`. -/
private def cor_f (t : GeneTree S) (g : Finset S → ℝ) (Y : L) (u : List Bool) : ℝ :=
  ∑ n ∈ t.leafSetAt u with ℓ.label n = Y,
    ℓ.imp n * ∑ u' ∈ offPath u (t.addrOf n), g (t.leafSetAt u')

variable {ℓ} {t : GeneTree S}

/-! ### The terms of the sums -/

private theorem cor_quartetsAt_eq (v : List Bool) (Z : Finset S) (X Y : L) :
    quartetsAt ℓ t v Z X Y = (∑ m ∈ t.leafSetAt (v ++ [false]),
      ∑ n ∈ t.leafSetAt (v ++ [true]), ∑ z ∈ Z, ∑ w ∈ Z, cor_q ℓ t X Y m n z w) / 2 := rfl

private theorem cor_bad_eq (X Y : L) :
    bad ℓ t X Y = (∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
      cor_q ℓ t X Y m n z w) / 2 := rfl

private theorem cor_fY0_eq (Y : L) (u : List Bool) : fY0 ℓ t Y u = cor_f ℓ t (gY ℓ Y) Y u := rfl

private theorem cor_fYX_eq (Y X : L) (u : List Bool) :
    fYX ℓ t Y X u = cor_f ℓ t (gXY ℓ X Y) Y u := rfl

/-- Exchanging `X` and `Y` exchanges `m` and `n`. -/
private theorem cor_q_swap (X Y : L) (m n z w : S) :
    cor_q ℓ t Y X m n z w = cor_q ℓ t X Y n m z w := by
  have e : (ℓ.label m = Y ∧ ℓ.label n = X ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ Y ∧
      ℓ.label z ≠ X ∧ ℓ.label w ≠ Y ∧ ℓ.label w ≠ X ∧ t.Displays m n z w) ↔
      (ℓ.label n = X ∧ ℓ.label m = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
        ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ t.Displays n m z w) := by
    rw [displays_swap_left]
    tauto
  unfold cor_q
  rw [if_congr e rfl rfl]
  split_ifs <;> ring

omit [DecidableEq S] in
/-- Leaves `z, w` with distinct labels other than those of `m` and `n` are distinct from each
other and from `m, n`. -/
private theorem cor_ne_of_labels {X Y : L} {m n z w : S} (hm : ℓ.label m = X)
    (hn : ℓ.label n = Y) (hzw : ℓ.label z ≠ ℓ.label w) (hz : ℓ.label z ∉ ({X, Y} : Finset L))
    (hw : ℓ.label w ∉ ({X, Y} : Finset L)) :
    z ≠ m ∧ z ≠ n ∧ w ≠ m ∧ w ≠ n ∧ z ≠ w := by
  refine ⟨fun e => hz ?_, fun e => hz ?_, fun e => hw ?_, fun e => hw ?_, fun e => hzw (by rw [e])⟩
  · rw [e, hm]; exact Finset.mem_insert_self X {Y}
  · rw [e, hn]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)
  · rw [e, hm]; exact Finset.mem_insert_self X {Y}
  · rw [e, hn]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)

/-- A quartet that adds to `B[X, Y]` is on four distinct leaves, `m` labelled `X` and `n` labelled
`Y`. -/
private theorem cor_q_ne_zero {X Y : L} {m n z w : S} (h : cor_q ℓ t X Y m n z w ≠ 0) :
    ℓ.label m = X ∧ ℓ.label n = Y ∧ z ≠ w ∧ z ≠ m ∧ z ≠ n ∧ w ≠ m ∧ w ≠ n ∧
      t.Displays m n z w := by
  unfold cor_q at h
  split_ifs at h with hc
  · obtain ⟨hm, hn, hzw, hzX, hzY, hwX, hwY, hD⟩ := hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := cor_ne_of_labels (ℓ := ℓ) hm hn hzw (by simp [hzX, hzY])
      (by simp [hwX, hwY])
    exact ⟨hm, hn, h5, h1, h2, h3, h4, hD⟩
  · exact absurd rfl h

/-- For `m` labelled `X` and `n` labelled `Y`, the weight of `m, n | z, w` in `B[X, Y]` is
`I(m) I(n)` times that of the pair `z, w`. -/
private theorem cor_q_eq {X Y : L} {m n : S} (hm : ℓ.label m = X) (hn : ℓ.label n = Y)
    (z w : S) :
    cor_q ℓ t X Y m n z w = ℓ.imp m * ℓ.imp n *
      (if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
        ℓ.label w ∉ ({X, Y} : Finset L) ∧ t.Displays m n z w then ℓ.imp z * ℓ.imp w else 0) := by
  have e : (ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
      ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ t.Displays m n z w) ↔
      (ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
        ℓ.label w ∉ ({X, Y} : Finset L) ∧ t.Displays m n z w) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, hm, hn, true_and]
    tauto
  unfold cor_q
  rw [if_congr e rfl rfl]
  split_ifs <;> ring

private theorem cor_q_eq_zero {X Y : L} {m n : S} (h : ¬ (ℓ.label m = X ∧ ℓ.label n = Y))
    (z w : S) : cor_q ℓ t X Y m n z w = 0 :=
  ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩

/-- The quartets counted at `v`, for `m` labelled `X` below `v.left` and `n` labelled `Y` below
`v.right`. -/
private theorem cor_quartetsAt_filter (v : List Bool) (Z : Finset S) (X Y : L) :
    quartetsAt ℓ t v Z X Y = ∑ m ∈ t.leafSetAt (v ++ [false]) with ℓ.label m = X,
      ∑ n ∈ t.leafSetAt (v ++ [true]) with ℓ.label n = Y,
        ℓ.imp m * ℓ.imp n * (cor_inner ℓ t X Y m n Z / 2) := by
  rw [cor_quartetsAt_eq, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : ℓ.label m = X
  · rw [ite_eq_left hm, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : ℓ.label n = Y
    · rw [ite_eq_left hn, cor_inner]
      simp_rw [cor_q_eq hm hn, ← Finset.mul_sum]
      ring
    · rw [ite_eq_right hn]
      simp [cor_q_eq_zero (t := t) (fun h => hn h.2)]
  · rw [ite_eq_right hm, Finset.sum_div]
    refine Finset.sum_eq_zero fun n _ => ?_
    simp [cor_q_eq_zero (t := t) (fun h => hm h.1)]

/-- A double sum over the pairs of `s` restricted to the pairs of `A ⊆ s`. -/
private theorem cor_sum_sum_restrict {s A : Finset S} (hA : A ⊆ s) (f : S → S → ℝ) :
    ∑ z ∈ s, ∑ w ∈ s, (if z ∈ A ∧ w ∈ A then f z w else 0) = ∑ z ∈ A, ∑ w ∈ A, f z w := by
  have h : ∀ z ∈ s, ∑ w ∈ s, (if z ∈ A ∧ w ∈ A then f z w else 0) =
      if z ∈ A then ∑ w ∈ A, f z w else 0 := by
    intro z _
    by_cases hz : z ∈ A
    · simp only [hz, true_and, ite_true]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA]
    · simp [hz]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_mem, Finset.inter_eq_right.2 hA]

/-- The leaves `z, w` of a quartet `m, n | z, w` that adds to `B[X, Y]`, with `m` below `v.left`
and `n` below `v.right`, are both above `v`, both below `v.left` or both below `v.right`. -/
private theorem cor_q_split (ht : t.leaves.Nodup) {v : List Bool} {X Y : L} {m n z w : S}
    (hm : m ∈ t.leafSetAt (v ++ [false])) (hn : n ∈ t.leafSetAt (v ++ [true]))
    (hz : z ∈ t.leafSet) (hw : w ∈ t.leafSet) :
    cor_q ℓ t X Y m n z w =
      (if z ∈ t.leafSetAbove v ∧ w ∈ t.leafSetAbove v then cor_q ℓ t X Y m n z w else 0) +
        (if z ∈ t.leafSetAt (v ++ [false]) ∧ w ∈ t.leafSetAt (v ++ [false])
          then cor_q ℓ t X Y m n z w else 0) +
        (if z ∈ t.leafSetAt (v ++ [true]) ∧ w ∈ t.leafSetAt (v ++ [true])
          then cor_q ℓ t X Y m n z w else 0) := by
  by_cases h0 : cor_q ℓ t X Y m n z w = 0
  · simp [h0]
  obtain ⟨-, -, hzw, hzm, hzn, hwm, hwn, hD⟩ := cor_q_ne_zero h0
  have hA : ∀ b : Bool, ∀ x, x ∈ t.leafSetAbove v → x ∉ t.leafSetAt (v ++ [b]) :=
    fun b x hx hx' => (Finset.mem_sdiff.1 hx).2
      (fdn_leafSetAt_subset_of_prefix t (List.prefix_append _ _) hx')
  have hlr := disjoint_leafSetAt_children ht v
  rcases (displays_iff_of_lca ht hm hn (mem_leafSet.1 hz) (mem_leafSet.1 hw) hzm hzn hwm hwn
    hzw).1 hD with ⟨h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩
  · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_right fun h => hA false z h1 h.1,
      ite_eq_right fun h => hA true z h1 h.1]
    ring
  · have hsub := (leafSetAt_offPath_subset ht hm hu).1
    rw [ite_eq_right fun h => hA false z h.1 (hsub h1), ite_eq_left ⟨hsub h1, hsub h2⟩,
      ite_eq_right fun h => Finset.disjoint_left.1 hlr (hsub h1) h.1]
    ring
  · have hsub := (leafSetAt_offPath_subset ht hn hu).1
    rw [ite_eq_right fun h => hA true z h.1 (hsub h1),
      ite_eq_right fun h => Finset.disjoint_left.1 hlr h.1 (hsub h1),
      ite_eq_left ⟨hsub h1, hsub h2⟩]
    ring

/-! ### Eq. 3 -/

/-- **Each pair of distinct leaves has one lowest common ancestor**, an internal vertex with one
of them below each child: a sum over the ordered pairs of distinct leaves is the sum, over the
internal vertices `v`, of the pairs with one leaf below `v.left` and the other below `v.right`. -/
private theorem cor_sum_pairs (ht : t.leaves.Nodup) (G : S → S → ℝ) (hG : ∀ m, G m m = 0) :
    ∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, G m n =
      ∑ v ∈ t.internalVertices,
        (∑ m ∈ t.leafSetAt (v ++ [false]), ∑ n ∈ t.leafSetAt (v ++ [true]), G m n +
          ∑ m ∈ t.leafSetAt (v ++ [true]), ∑ n ∈ t.leafSetAt (v ++ [false]), G m n) := by
  have hmaps : ∀ p ∈ (t.leafSet ×ˢ t.leafSet).filter (fun p : S × S => p.1 ≠ p.2),
      t.lca p.1 p.2 ∈ t.internalVertices := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_leafSet] at hp
    exact mem_internalVertices.2 (lca_spec ht hp.1.1 hp.1.2 hp.2).1
  have hfib : ∀ v, (t.leafSet ×ˢ t.leafSet).filter
      (fun p : S × S => p.1 ≠ p.2 ∧ t.lca p.1 p.2 = v) =
        t.leafSetAt (v ++ [false]) ×ˢ t.leafSetAt (v ++ [true]) ∪
          t.leafSetAt (v ++ [true]) ×ˢ t.leafSetAt (v ++ [false]) := by
    intro v
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, rfl⟩
      obtain ⟨-, c, hc⟩ := lca_spec ht (mem_leafSet.1 ha) (mem_leafSet.1 hb) hab
      cases c
      · exact Or.inl hc
      · exact Or.inr hc
    · have hd := disjoint_leafSetAt_children ht v
      rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨⟨leafSetAt_subset t _ ha, leafSetAt_subset t _ hb⟩,
          fun e => Finset.disjoint_left.1 hd ha (by rwa [e]), lca_eq_of_mem ht (b := false) ha hb⟩
      · exact ⟨⟨leafSetAt_subset t _ ha, leafSetAt_subset t _ hb⟩,
          fun e => Finset.disjoint_left.1 hd hb (by rwa [← e]), lca_eq_of_mem ht (b := true) ha hb⟩
  rw [← Finset.sum_product' t.leafSet t.leafSet G,
    ← Finset.sum_filter_of_ne (p := fun p : S × S => p.1 ≠ p.2) (fun p _ h e => h (by
      rw [← e]; exact hG p.1)),
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.filter_filter, hfib v, Finset.sum_union, Finset.sum_product', Finset.sum_product']
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Finset.mem_product] at h1 h2
  exact Finset.disjoint_left.1 (disjoint_leafSetAt_children ht v) h1.1 h2.1

/-- **Supplement, Eq. 3** (`supp:eq:3`): `B[X, Y] = B[Y, X] = ∑_{v ∈ V(T)} (B_v[X, Y] + B_v[Y, X])`. -/
theorem supp_equation3 (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    bad ℓ t X Y = bad ℓ t Y X ∧
      bad ℓ t X Y = ∑ v ∈ t.internalVertices, (Bv ℓ t v X Y + Bv ℓ t v Y X) := by
  have key : ∀ {X Y : L}, X ≠ Y →
      bad ℓ t X Y = ∑ v ∈ t.internalVertices, (Bv ℓ t v X Y + Bv ℓ t v Y X) := by
    intro X Y hXY
    have hG : ∀ m, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet, cor_q ℓ t X Y m m z w = 0 := by
      intro m
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => ?_
      by_contra h
      obtain ⟨h1, h2, -⟩ := cor_q_ne_zero h
      exact hXY (h1.symm.trans h2)
    rw [cor_bad_eq, cor_sum_pairs ht _ hG, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h2 : ∑ m ∈ t.leafSetAt (v ++ [true]), ∑ n ∈ t.leafSetAt (v ++ [false]),
        ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet, cor_q ℓ t X Y m n z w =
          ∑ m ∈ t.leafSetAt (v ++ [false]), ∑ n ∈ t.leafSetAt (v ++ [true]),
            ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet, cor_q ℓ t Y X m n z w := by
      rw [Finset.sum_comm]
      simp only [cor_q_swap X Y]
    rw [Bv, Bv, cor_quartetsAt_eq, cor_quartetsAt_eq, add_div, h2]
  refine ⟨?_, key hXY⟩
  rw [key hXY, key hXY.symm]
  exact Finset.sum_congr rfl fun v _ => add_comm _ _

/-- `supp:lem5`, the proof: `B_v[X, Y] = A_v[X, Y] + L_v[X, Y] + R_v[X, Y]`: a quartet `m, n | z, w` with `m` below `v.left`
and `n` below `v.right` has `z, w` both above `v`, both below `v.left` or both below `v.right` (the
proof of Lemma 5). -/
theorem Bv_eq (ht : t.leaves.Nodup) (v : List Bool) (X Y : L) :
    Bv ℓ t v X Y = Av ℓ t v X Y + Lv ℓ t v X Y + Rv ℓ t v X Y := by
  simp only [Bv, Av, Lv, Rv, cor_quartetsAt_eq]
  rw [← add_div, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← cor_sum_sum_restrict (A := t.leafSetAbove v) (s := t.leafSet) Finset.sdiff_subset,
    ← cor_sum_sum_restrict (A := t.leafSetAt (v ++ [false])) (s := t.leafSet)
      (leafSetAt_subset t _),
    ← cor_sum_sum_restrict (A := t.leafSetAt (v ++ [true])) (s := t.leafSet)
      (leafSetAt_subset t _),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w hw => cor_q_split ht hm hn hz hw

/-- `supp:case2-zero`: for a singleton `X` labelling the leaf `x`, "both of these quantities
[`B_v[X, Y]` and `B_v[Y, X]`] will equal zero (and do not need to be computed) for vertices that
are not on the path from the singleton `X` to the root". -/
theorem supp_case2_zero (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {x : S}
    (hx : ℓ.isArt (ℓ.label x) = false) {v : List Bool} (hv : ¬ v <+: t.addrOf x) (Y : L) :
    Bv ℓ t v (ℓ.label x) Y = 0 ∧ Bv ℓ t v Y (ℓ.label x) = 0 := by
  -- the only leaf labelled `X` is `x`, and it is below neither child of `v`
  have hxv : ∀ m, ℓ.label m = ℓ.label x → ∀ b : Bool, m ∉ t.leafSetAt (v ++ [b]) := by
    intro m hm b h
    obtain rfl : x = m := hℓ.eq_of_label_eq x m hx hm.symm
    exact hv ((List.prefix_append v [b]).trans ((mem_leafSetAt_iff ht).1 h).2)
  constructor
  · rw [Bv, cor_quartetsAt_eq, Finset.sum_eq_zero, zero_div]
    intro m hm
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun z _ =>
      Finset.sum_eq_zero fun w _ => ?_
    by_contra h
    exact hxv m (cor_q_ne_zero h).1 false hm
  · rw [Bv, cor_quartetsAt_eq, Finset.sum_eq_zero, zero_div]
    intro m _
    refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun z _ =>
      Finset.sum_eq_zero fun w _ => ?_
    by_contra h
    exact hxv n (cor_q_ne_zero h).2.1 true hn

/-- The recurrence of Eqs. 8 and 9 for any function `g` of the leaf sets: a leaf `n` below
`u.left` has `P(u, n) = {u.right} ∪ P(u.left, n)`, and one below `u.right` has
`P(u, n) = {u.left} ∪ P(u.right, n)`. -/
private theorem cor_f_rec (ht : t.leaves.Nodup) (g : Finset S → ℝ) (Y : L) {u : List Bool} :
    (∀ z, t.subtreeAt u = some (.leaf z) → cor_f ℓ t g Y u = 0) ∧
      (t.IsInternal u → cor_f ℓ t g Y u =
        cor_f ℓ t g Y (u ++ [false]) + cor_f ℓ t g Y (u ++ [true]) +
          cnt ℓ Y (t.leafSetAt (u ++ [false])) * g (t.leafSetAt (u ++ [true])) +
          cnt ℓ Y (t.leafSetAt (u ++ [true])) * g (t.leafSetAt (u ++ [false]))) := by
  constructor
  · -- at a leaf `z`, `P(u, z)` is empty
    intro z hz
    refine Finset.sum_eq_zero fun n hn => ?_
    have hLu : t.leafSetAt u = {z} := by simp [leafSetAt, hz, leafSet_leaf]
    have hn' := (Finset.mem_filter.1 hn).1
    obtain ⟨hnt, d, hd⟩ := (mem_leafSetAt_iff ht).1 hn'
    rw [hLu, Finset.mem_singleton] at hn'
    subst hn'
    have hd' : d = [] := by
      cases d with
      | nil => rfl
      | cons b d =>
        have := subtreeAt_addrOf hnt
        rw [← hd, subtreeAt_append, hz] at this
        simp [subtreeAt] at this
    subst hd'
    rw [List.append_nil] at hd
    have hP : offPath u (t.addrOf n) = ∅ := by
      rw [← hd]
      simp [offPath, Finset.filter_eq_empty_iff]
    rw [hP, Finset.sum_empty, mul_zero]
  · rintro ⟨l, r, hlr⟩
    have hsplit : ∀ b : Bool, ∀ n ∈ t.leafSetAt (u ++ [b]),
        ∑ u' ∈ offPath u (t.addrOf n), g (t.leafSetAt u') = g (t.leafSetAt (u ++ [!b])) +
          ∑ u' ∈ offPath (u ++ [b]) (t.addrOf n), g (t.leafSetAt u') := by
      intro b n hn
      have hp := ((mem_leafSetAt_iff ht).1 hn).2
      rw [← pathSum_sub_pathSum t g hp,
        ← pathSum_sub_pathSum t g ((List.prefix_append u [b]).trans hp),
        pathSum_append_singleton]
      ring
    have hside : ∀ b : Bool, ∑ n ∈ t.leafSetAt (u ++ [b]) with ℓ.label n = Y,
        ℓ.imp n * ∑ u' ∈ offPath u (t.addrOf n), g (t.leafSetAt u') =
          cnt ℓ Y (t.leafSetAt (u ++ [b])) * g (t.leafSetAt (u ++ [!b])) +
            cor_f ℓ t g Y (u ++ [b]) := by
      intro b
      rw [cnt, cor_f, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hsplit b n (Finset.mem_filter.1 hn).1]
      ring
    have h0 := hside false
    have h1 := hside true
    simp only [Bool.not_false, Bool.not_true] at h0 h1
    rw [cor_f, leafSetAt_eq_union ⟨l, r, hlr⟩, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter (disjoint_leafSetAt_children ht u)), h0, h1]
    ring

/-- **Supplement, Eq. 8** (`supp:eq:8`), the recurrence of `f_{Y,0}` that Algorithm 1 computes:
`f_{Y,0}[leaf] = 0` and `f_{Y,0}[u] = f_{Y,0}[u.left] + f_{Y,0}[u.right] + c_Y[u.left] g_Y[u.right] +
c_Y[u.right] g_Y[u.left]`. -/
theorem supp_equation8 (ht : t.leaves.Nodup) (Y : L) {u : List Bool} :
    (∀ z, t.subtreeAt u = some (.leaf z) → fY0 ℓ t Y u = 0) ∧
      (t.IsInternal u → fY0 ℓ t Y u =
        fY0 ℓ t Y (u ++ [false]) + fY0 ℓ t Y (u ++ [true]) +
          cnt ℓ Y (t.leafSetAt (u ++ [false])) * gY ℓ Y (t.leafSetAt (u ++ [true])) +
          cnt ℓ Y (t.leafSetAt (u ++ [true])) * gY ℓ Y (t.leafSetAt (u ++ [false]))) := by
  simp only [cor_fY0_eq]
  exact cor_f_rec ht (gY ℓ Y) Y

/-- **Supplement, Eq. 9** (`supp:eq:9`), the recurrence of `f_{Y,X}`: `f_{Y,X}[v] = f_{Y,X}[v.left] +
f_{Y,X}[v.right] + c_Y[v.left] g_{X,Y}[v.right] + c_Y[v.right] g_{X,Y}[v.left]`, and `0` at a leaf. -/
theorem supp_equation9 (ht : t.leaves.Nodup) (Y X : L) {u : List Bool} :
    (∀ z, t.subtreeAt u = some (.leaf z) → fYX ℓ t Y X u = 0) ∧
      (t.IsInternal u → fYX ℓ t Y X u =
        fYX ℓ t Y X (u ++ [false]) + fYX ℓ t Y X (u ++ [true]) +
          cnt ℓ Y (t.leafSetAt (u ++ [false])) * gXY ℓ X Y (t.leafSetAt (u ++ [true])) +
          cnt ℓ Y (t.leafSetAt (u ++ [true])) * gXY ℓ X Y (t.leafSetAt (u ++ [false]))) := by
  simp only [cor_fYX_eq]
  exact cor_f_rec ht (gXY ℓ X Y) Y

/-! ### Lemma 4 -/

/-- With `m` below `v.left` and `n` below `v.right`, the quartets `m, n | z, w` with `z, w` below
`v.right` are those with `z, w` in one subtree adjacent to the path from `v.right` down to `n`. -/
private theorem cor_displays_right (ht : t.leaves.Nodup) {v : List Bool} {m n z w : S}
    (hm : m ∈ t.leafSetAt (v ++ [false])) (hn : n ∈ t.leafSetAt (v ++ [true]))
    (hz : z ∈ t.leafSetAt (v ++ [true])) (hw : w ∈ t.leafSetAt (v ++ [true]))
    (hzm : z ≠ m) (hzn : z ≠ n) (hwm : w ≠ m) (hwn : w ≠ n) (hzw : z ≠ w) :
    t.Displays m n z w ↔
      ∃ u ∈ offPath (v ++ [true]) (t.addrOf n), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u := by
  rw [displays_iff_of_lca ht hm hn (mem_leafSet.1 (leafSetAt_subset t _ hz))
    (mem_leafSet.1 (leafSetAt_subset t _ hw)) hzm hzn hwm hwn hzw]
  constructor
  · rintro (⟨h, -⟩ | ⟨u, hu, hzu, -⟩ | h)
    · exact absurd (fdn_leafSetAt_subset_of_prefix t (List.prefix_append _ _) hz)
        (Finset.mem_sdiff.1 h).2
    · exact absurd hz (Finset.disjoint_left.1 (disjoint_leafSetAt_children ht v)
        ((leafSetAt_offPath_subset ht hm hu).1 hzu))
    · exact h
  · exact fun h => Or.inr (Or.inr h)

/-- With `m` below `v.left` and `n` below `v.right`, the quartets `m, n | z, w` with `z, w` below
`v.left` are those with `z, w` in one subtree adjacent to the path from `v.left` down to `m`. -/
private theorem cor_displays_left (ht : t.leaves.Nodup) {v : List Bool} {m n z w : S}
    (hm : m ∈ t.leafSetAt (v ++ [false])) (hn : n ∈ t.leafSetAt (v ++ [true]))
    (hz : z ∈ t.leafSetAt (v ++ [false])) (hw : w ∈ t.leafSetAt (v ++ [false]))
    (hzm : z ≠ m) (hzn : z ≠ n) (hwm : w ≠ m) (hwn : w ≠ n) (hzw : z ≠ w) :
    t.Displays m n z w ↔
      ∃ u ∈ offPath (v ++ [false]) (t.addrOf m), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u := by
  rw [displays_iff_of_lca ht hm hn (mem_leafSet.1 (leafSetAt_subset t _ hz))
    (mem_leafSet.1 (leafSetAt_subset t _ hw)) hzm hzn hwm hwn hzw]
  constructor
  · rintro (⟨h, -⟩ | h | ⟨u, hu, hzu, -⟩)
    · exact absurd (fdn_leafSetAt_subset_of_prefix t (List.prefix_append _ _) hz)
        (Finset.mem_sdiff.1 h).2
    · exact h
    · exact absurd ((leafSetAt_offPath_subset ht hn hu).1 hzu)
        (Finset.disjoint_left.1 (disjoint_leafSetAt_children ht v) hz)
  · exact fun h => Or.inr (Or.inl h)

omit [DecidableEq S] in
private theorem cor_sum_comm3 {β : Type*} (s : Finset S) (P : Finset β) (F : S → S → β → ℝ) :
    ∑ z ∈ s, ∑ w ∈ s, ∑ u ∈ P, F z w u = ∑ u ∈ P, ∑ z ∈ s, ∑ w ∈ s, F z w u :=
  calc _ = ∑ z ∈ s, ∑ u ∈ P, ∑ w ∈ s, F z w u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The pairs `z, w` below a vertex `a` with `m, n | z, w` displayed, when these are the pairs in
one subtree adjacent to the path from `a` down to the leaf `k`:
`∑_{u ∈ P(a, k)} ∑_{z, w ∈ L(u) : Z ≠ W ≠ X ≠ Y} I(z) I(w)`, the subtrees being disjoint. -/
private theorem cor_inner_offPath (ht : t.leaves.Nodup) {a : List Bool} {X Y : L} {k m n : S}
    (hmX : ℓ.label m = X) (hnY : ℓ.label n = Y) (hk : k ∈ t.leafSetAt a)
    (hD : ∀ z ∈ t.leafSetAt a, ∀ w ∈ t.leafSetAt a, z ≠ m → z ≠ n → w ≠ m → w ≠ n → z ≠ w →
      (t.Displays m n z w ↔
        ∃ u ∈ offPath a (t.addrOf k), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u)) :
    cor_inner ℓ t X Y m n (t.leafSetAt a) =
      2 * ∑ u ∈ offPath a (t.addrOf k), pairWeight ℓ {X, Y} (t.leafSetAt u) := by
  have hpt : ∀ z ∈ t.leafSetAt a, ∀ w ∈ t.leafSetAt a,
      (if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
        ℓ.label w ∉ ({X, Y} : Finset L) ∧ t.Displays m n z w then ℓ.imp z * ℓ.imp w else 0) =
      ∑ u ∈ offPath a (t.addrOf k), (if z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u then
        (if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
          ℓ.label w ∉ ({X, Y} : Finset L) then ℓ.imp z * ℓ.imp w else 0) else 0) := by
    intro z hz w hw
    by_cases h : ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
        ℓ.label w ∉ ({X, Y} : Finset L)
    · obtain ⟨hzm, hzn, hwm, hwn, hzw⟩ := cor_ne_of_labels hmX hnY h.1 h.2.1 h.2.2
      have hiff := hD z hz w hw hzm hzn hwm hwn hzw
      by_cases hex : ∃ u ∈ offPath a (t.addrOf k), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u
      · obtain ⟨u, hu, hzu, hwu⟩ := hex
        rw [ite_eq_left ⟨h.1, h.2.1, h.2.2, hiff.2 ⟨u, hu, hzu, hwu⟩⟩,
          Finset.sum_eq_single_of_mem u hu, ite_eq_left ⟨hzu, hwu⟩, ite_eq_left h]
        intro u' hu' hne
        exact ite_eq_right fun h' => Finset.disjoint_left.1
          (disjoint_leafSetAt_offPath ht hu hu' (Ne.symm hne)) hzu h'.1
      · rw [ite_eq_right fun h' => hex (hiff.1 h'.2.2.2)]
        exact (Finset.sum_eq_zero fun u hu => ite_eq_right fun h' => hex ⟨u, hu, h'⟩).symm
    · rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩]
      exact (Finset.sum_eq_zero fun u _ => by rw [ite_eq_right h, ite_self]).symm
  rw [cor_inner, Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => hpt z hz w hw,
    cor_sum_comm3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [cor_sum_sum_restrict (leafSetAt_offPath_subset ht hk hu).1, pairWeight]
  ring

/-- The pairs `z, w` above `v`, for `m` below `v.left` and `n` below `v.right`: every such quartet
`m, n | z, w` is displayed. -/
private theorem cor_inner_above (ht : t.leaves.Nodup) {v : List Bool} {X Y : L} {m n : S}
    (hm : m ∈ t.leafSetAt (v ++ [false])) (hn : n ∈ t.leafSetAt (v ++ [true]))
    (hmX : ℓ.label m = X) (hnY : ℓ.label n = Y) :
    cor_inner ℓ t X Y m n (t.leafSetAbove v) = 2 * pairWeight ℓ {X, Y} (t.leafSetAbove v) := by
  have h : cor_inner ℓ t X Y m n (t.leafSetAbove v) =
      ∑ z ∈ t.leafSetAbove v, ∑ w ∈ t.leafSetAbove v,
        (if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
          ℓ.label w ∉ ({X, Y} : Finset L) then ℓ.imp z * ℓ.imp w else 0) := by
    unfold cor_inner
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => ?_
    by_cases hc : ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
        ℓ.label w ∉ ({X, Y} : Finset L)
    · obtain ⟨hzm, hzn, hwm, hwn, hzw⟩ := cor_ne_of_labels hmX hnY hc.1 hc.2.1 hc.2.2
      rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, (displays_iff_of_lca ht hm hn
        (mem_leafSet.1 (Finset.mem_sdiff.1 hz).1) (mem_leafSet.1 (Finset.mem_sdiff.1 hw).1)
        hzm hzn hwm hwn hzw).2 (Or.inl ⟨hz, hw⟩)⟩]
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩]
  rw [h, pairWeight]
  ring

/-- `R_v[X, Y] = c_X[v.left] ∑_{n ∈ L(v.right) : N = Y} I(n) ∑_{u ∈ P(v.right, n)}
∑_{z, w ∈ L(u) : Z ≠ W ≠ X ≠ Y} I(z) I(w)`. -/
private theorem cor_Rv (ht : t.leaves.Nodup) (v : List Bool) (X Y : L) :
    Rv ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) *
      cor_f ℓ t (pairWeight ℓ {X, Y}) Y (v ++ [true]) := by
  rw [Rv, cor_quartetsAt_filter, cnt, cor_f, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hm, hmX⟩ := Finset.mem_filter.1 hm
  obtain ⟨hn, hnY⟩ := Finset.mem_filter.1 hn
  rw [cor_inner_offPath ht hmX hnY hn fun z hz w hw => cor_displays_right ht hm hn hz hw]
  ring

/-- `L_v[X, Y] = c_Y[v.right] ∑_{m ∈ L(v.left) : M = X} I(m) ∑_{u ∈ P(v.left, m)}
∑_{z, w ∈ L(u) : Z ≠ W ≠ X ≠ Y} I(z) I(w)`. -/
private theorem cor_Lv (ht : t.leaves.Nodup) (v : List Bool) (X Y : L) :
    Lv ℓ t v X Y = cnt ℓ Y (t.leafSetAt (v ++ [true])) *
      cor_f ℓ t (pairWeight ℓ {X, Y}) X (v ++ [false]) := by
  rw [Lv, cor_quartetsAt_filter, cnt, cor_f, Finset.sum_mul_sum]
  refine Finset.sum_comm.trans
    (Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_)
  obtain ⟨hm, hmX⟩ := Finset.mem_filter.1 hm
  obtain ⟨hn, hnY⟩ := Finset.mem_filter.1 hn
  rw [cor_inner_offPath ht hmX hnY hm fun z hz w hw => cor_displays_left ht hm hn hz hw]
  ring

/-- `A_v[X, Y] = c_X[v.left] c_Y[v.right] ∑_{z, w ∈ L(v.above) : Z ≠ W ≠ X ≠ Y} I(z) I(w)`. -/
private theorem cor_Av (ht : t.leaves.Nodup) (v : List Bool) (X Y : L) :
    Av ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) * cnt ℓ Y (t.leafSetAt (v ++ [true])) *
      pairWeight ℓ {X, Y} (t.leafSetAbove v) := by
  rw [Av, cor_quartetsAt_filter, cnt, cnt, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hm, hmX⟩ := Finset.mem_filter.1 hm
  obtain ⟨hn, hnY⟩ := Finset.mem_filter.1 hn
  rw [cor_inner_above ht hm hn hmX hnY]
  ring

omit [DecidableEq S] in
/-- The leaves of `s` labelled by a singleton `D` that labels the leaf `d ∈ s`: `d` alone. -/
theorem cor_filter_label_eq_singleton (hℓ : ℓ.IsValid) {D : L} (hD : ℓ.isArt D = false)
    {s : Finset S} {d : S} (hd : d ∈ s) (hdD : ℓ.label d = D) :
    s.filter (fun n => ℓ.label n = D) = {d} := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hn⟩
    exact (hℓ.eq_of_label_eq d n (by rw [hdD]; exact hD) (hdD.trans hn.symm)).symm
  · rintro rfl
    exact ⟨hd, hdD⟩

omit [DecidableEq S] in
/-- `c_D = I(d) = 1` for a singleton `D` labelling the leaf `d ∈ s`. -/
private theorem cor_cnt_singleton (hℓ : ℓ.IsValid) {D : L} (hD : ℓ.isArt D = false)
    {s : Finset S} {d : S} (hd : d ∈ s) (hdD : ℓ.label d = D) : cnt ℓ D s = 1 := by
  rw [cnt, cor_filter_label_eq_singleton hℓ hD hd hdD, Finset.sum_singleton,
    hℓ.imp_eq_one d (by rw [hdD]; exact hD)]

/-- For a singleton `D` labelling the leaf `d` below `a`, the prefix-sum technique:
`∑_{u ∈ P(a, d)} g[u] = p[d] - p[a]`. -/
private theorem cor_f_singleton (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {g : Finset S → ℝ}
    {D : L} (hD : ℓ.isArt D = false) {a : List Bool} {d : S} (hd : d ∈ t.leafSetAt a)
    (hdD : ℓ.label d = D) : cor_f ℓ t g D a = t.pathSum g (t.addrOf d) - t.pathSum g a := by
  rw [cor_f, cor_filter_label_eq_singleton hℓ hD hd hdD, Finset.sum_singleton,
    hℓ.imp_eq_one d (by rw [hdD]; exact hD), one_mul,
    pathSum_sub_pathSum t g ((mem_leafSetAt_iff ht).1 hd).2]

private theorem cor_f_congr {g g' : Finset S → ℝ} {D : L} {a : List Bool}
    (h : ∀ n ∈ t.leafSetAt a, ℓ.label n = D → ∀ u ∈ offPath a (t.addrOf n),
      g (t.leafSetAt u) = g' (t.leafSetAt u)) :
    cor_f ℓ t g D a = cor_f ℓ t g' D a := by
  unfold cor_f
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn, hnD⟩ := Finset.mem_filter.1 hn
  rw [Finset.sum_congr rfl fun u hu => h n hn hnD u hu]

/-- Excluding the one label `D`, which labels no species of `s`, changes nothing. -/
private theorem cor_pairWeight_singleton {D : L} {s : Finset S} (hD : ∀ m ∈ s, ℓ.label m ≠ D) :
    pairWeight ℓ {D} s = pairWeight ℓ ∅ s := by
  rw [← Finset.insert_empty]
  exact pairWeight_insert_of_not_mem ℓ hD

omit [DecidableEq S] [DecidableEq L] in
/-- A singleton `D` labels no species of a set without its leaf `d`. -/
private theorem cor_label_ne (hℓ : ℓ.IsValid) {D : L} (hD : ℓ.isArt D = false) {d : S}
    (hdD : ℓ.label d = D) {s : Finset S} (hds : d ∉ s) : ∀ z ∈ s, ℓ.label z ≠ D := by
  intro z hz hzD
  obtain rfl : d = z := hℓ.eq_of_label_eq d z (by rw [hdD]; exact hD) (hdD.trans hzD.symm)
  exact hds hz

/-- **Lemma 4, Eq. 14** (`supp:lem4`): `R_v[X, Y]`, the quartets with `Z, W` below `v.right`, for a
taxon `X` below `v.left`:
`c_X[v.left] f_{Y,X}[v.right]` if both are artificial; `f_{Y,0}[v.right]` if only `Y` is;
`c_X[v.left] (p_X[y] - p_X[v.right])` if only `X` is; `p₀[y] - p₀[v.right]` if both are
singletons, `y` the leaf labelled `Y`. The paper states Lemma 4 for "an internal node in `T`" `v`,
with `X` "below `v.left`" and `Y` "below `v.right`". Eq. 14 holds without `v` internal (a leaf below
`v.left` makes it so) and without `Y` below `v.right` (when no leaf below `v.right` is labelled `Y`,
`R_v[X, Y]` and the formulas of the first two cases are `0`). The proof of the case of two
artificial taxa ends with `c_X[v.left] · f_{Y,X}[v.left]`, a misprint for `f_{Y,X}[v.right]`, which
Eq. 14 has (docs/TreeQmc/REPORT.md, E6). -/
theorem lemma4_R (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {v : List Bool}
    {X Y : L} (hXY : X ≠ Y) (hX : ∃ m ∈ t.leafSetAt (v ++ [false]), ℓ.label m = X) :
    (ℓ.isArt X = true → ℓ.isArt Y = true →
        Rv ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) * fYX ℓ t Y X (v ++ [true])) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = true → Rv ℓ t v X Y = fY0 ℓ t Y (v ++ [true])) ∧
      (ℓ.isArt X = true → ℓ.isArt Y = false → ∀ y ∈ t.leafSetAt (v ++ [true]), ℓ.label y = Y →
        Rv ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) *
          (pY ℓ t X (t.addrOf y) - pY ℓ t X (v ++ [true]))) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = false → ∀ y ∈ t.leafSetAt (v ++ [true]), ℓ.label y = Y →
        Rv ℓ t v X Y = p0 ℓ t (t.addrOf y) - p0 ℓ t (v ++ [true])) := by
  obtain ⟨x0, hx0, hx0X⟩ := hX
  have hd := disjoint_leafSetAt_children ht v
  -- a singleton `X` labels no leaf below `v.right`
  have hoX : ℓ.isArt X = false → ∀ n ∈ t.leafSetAt (v ++ [true]),
      ∀ u ∈ offPath (v ++ [true]) (t.addrOf n), ∀ z ∈ t.leafSetAt u, ℓ.label z ≠ X :=
    fun hXa n hn u hu => cor_label_ne hℓ hXa hx0X fun h =>
      Finset.disjoint_left.1 hd hx0 ((leafSetAt_offPath_subset ht hn hu).1 h)
  -- a singleton `Y` labels no leaf of the subtrees off the path to its leaf
  have hoY : ℓ.isArt Y = false → ∀ n ∈ t.leafSetAt (v ++ [true]), ℓ.label n = Y →
      ∀ u ∈ offPath (v ++ [true]) (t.addrOf n), ∀ z ∈ t.leafSetAt u, ℓ.label z ≠ Y :=
    fun hYa n hn hnY u hu => cor_label_ne hℓ hYa hnY (leafSetAt_offPath_subset ht hn hu).2
  rw [cor_Rv ht]
  refine ⟨fun hXa hYa => ?_, fun hXa hYa => ?_, fun hXa hYa y hy hyY => ?_,
    fun hXa hYa y hy hyY => ?_⟩
  · rw [cor_fYX_eq]
    congr 1
    exact cor_f_congr fun n _ _ u _ => pairWeight_pair_eq_gXY hℓ hXa hYa hXY _
  · rw [cor_cnt_singleton hℓ hXa hx0 hx0X, one_mul, cor_fY0_eq]
    exact cor_f_congr fun n hn _ u hu => by
      rw [pairWeight_insert_of_not_mem ℓ (hoX hXa n hn u hu), pairWeight_singleton_eq_gY hℓ hYa]
  · rw [pY, pY, ← cor_f_singleton hℓ ht hYa hy hyY]
    congr 1
    exact cor_f_congr fun n hn hnY u hu => by
      rw [Finset.pair_comm, pairWeight_insert_of_not_mem ℓ (hoY hYa n hn hnY u hu),
        pairWeight_singleton_eq_gY hℓ hXa]
  · rw [cor_cnt_singleton hℓ hXa hx0 hx0X, one_mul, p0, p0, ← cor_f_singleton hℓ ht hYa hy hyY]
    exact cor_f_congr fun n hn hnY u hu => by
      rw [pairWeight_insert_of_not_mem ℓ (hoX hXa n hn u hu),
        cor_pairWeight_singleton (hoY hYa n hn hnY u hu), lemma1 hℓ]

/-- **Lemma 4, Eq. 15** (`supp:lem4`): `L_v[X, Y]`, the quartets with `Z, W` below `v.left`, for a
taxon `Y` below `v.right`:
`c_Y[v.right] f_{X,Y}[v.left]` if both are artificial; `f_{X,0}[v.left]` if only `X` is;
`c_Y[v.right] (p_Y[x] - p_Y[v.left])` if only `Y` is; `p₀[x] - p₀[v.left]` if both are
singletons, `x` the leaf labelled `X`. Eq. 15 as printed attaches the two middle cases to the
opposite conditions, a misprint (docs/TreeQmc/REPORT.md, E6). Eq. 15 holds without `v` internal (a
leaf below `v.right` makes it so) and without `X` below `v.left` (when no leaf below `v.left` is
labelled `X`, `L_v[X, Y]` and the formulas of the first two cases are `0`). -/
theorem lemma4_L (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {v : List Bool}
    {X Y : L} (hXY : X ≠ Y) (hY : ∃ n ∈ t.leafSetAt (v ++ [true]), ℓ.label n = Y) :
    (ℓ.isArt X = true → ℓ.isArt Y = true →
        Lv ℓ t v X Y = cnt ℓ Y (t.leafSetAt (v ++ [true])) * fYX ℓ t X Y (v ++ [false])) ∧
      (ℓ.isArt X = true → ℓ.isArt Y = false → Lv ℓ t v X Y = fY0 ℓ t X (v ++ [false])) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = true → ∀ x ∈ t.leafSetAt (v ++ [false]), ℓ.label x = X →
        Lv ℓ t v X Y = cnt ℓ Y (t.leafSetAt (v ++ [true])) *
          (pY ℓ t Y (t.addrOf x) - pY ℓ t Y (v ++ [false]))) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = false → ∀ x ∈ t.leafSetAt (v ++ [false]), ℓ.label x = X →
        Lv ℓ t v X Y = p0 ℓ t (t.addrOf x) - p0 ℓ t (v ++ [false])) := by
  obtain ⟨y0, hy0, hy0Y⟩ := hY
  have hd := disjoint_leafSetAt_children ht v
  -- a singleton `Y` labels no leaf below `v.left`
  have hoY : ℓ.isArt Y = false → ∀ m ∈ t.leafSetAt (v ++ [false]),
      ∀ u ∈ offPath (v ++ [false]) (t.addrOf m), ∀ z ∈ t.leafSetAt u, ℓ.label z ≠ Y :=
    fun hYa m hm u hu => cor_label_ne hℓ hYa hy0Y fun h =>
      Finset.disjoint_left.1 hd ((leafSetAt_offPath_subset ht hm hu).1 h) hy0
  -- a singleton `X` labels no leaf of the subtrees off the path to its leaf
  have hoX : ℓ.isArt X = false → ∀ m ∈ t.leafSetAt (v ++ [false]), ℓ.label m = X →
      ∀ u ∈ offPath (v ++ [false]) (t.addrOf m), ∀ z ∈ t.leafSetAt u, ℓ.label z ≠ X :=
    fun hXa m hm hmX u hu => cor_label_ne hℓ hXa hmX (leafSetAt_offPath_subset ht hm hu).2
  rw [cor_Lv ht]
  refine ⟨fun hXa hYa => ?_, fun hXa hYa => ?_, fun hXa hYa x hx hxX => ?_,
    fun hXa hYa x hx hxX => ?_⟩
  · rw [cor_fYX_eq, Finset.pair_comm]
    congr 1
    exact cor_f_congr fun n _ _ u _ => pairWeight_pair_eq_gXY hℓ hYa hXa hXY.symm _
  · rw [cor_cnt_singleton hℓ hYa hy0 hy0Y, one_mul, cor_fY0_eq]
    exact cor_f_congr fun m hm _ u hu => by
      rw [Finset.pair_comm, pairWeight_insert_of_not_mem ℓ (hoY hYa m hm u hu),
        pairWeight_singleton_eq_gY hℓ hXa]
  · rw [pY, pY, ← cor_f_singleton hℓ ht hXa hx hxX]
    congr 1
    exact cor_f_congr fun m hm hmX u hu => by
      rw [pairWeight_insert_of_not_mem ℓ (hoX hXa m hm hmX u hu),
        pairWeight_singleton_eq_gY hℓ hYa]
  · rw [cor_cnt_singleton hℓ hYa hy0 hy0Y, one_mul, p0, p0, ← cor_f_singleton hℓ ht hXa hx hxX]
    exact cor_f_congr fun m hm hmX u hu => by
      rw [pairWeight_insert_of_not_mem ℓ (hoX hXa m hm hmX u hu),
        cor_pairWeight_singleton (hoY hYa m hm u hu), lemma1 hℓ]

/-- **Lemma 4, Eq. 16** (`supp:lem4`): `A_v[X, Y]`, the quartets with `Z, W` above `v`, for a taxon
`X` below `v.left` and `Y` below `v.right`:
`c_X[v.left] c_Y[v.right] g_{X,Y}[v.above]` if both are artificial; `c_Y[v.right] g_Y[v.above]` if
only `Y` is; `c_X[v.left] g_X[v.above]` if only `X` is; `g₀[v.above]` if both are singletons.
Eq. 16 as printed has `c_Y[v.left]` and `c_X[v.right]` in the middle cases, a misprint
(docs/TreeQmc/REPORT.md, E6). A singleton among `X, Y` labels its one leaf, below `v.left` or
`v.right`, and no leaf above `v`: the singleton cases exclude nothing more from `v.above`, and the
proof's "decreasing `c₀[u]` by `I(x) = 1`" does not apply there. Eq. 16 holds without `v` internal
(a leaf below `v.left` makes it so). -/
theorem lemma4_A (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {v : List Bool}
    {X Y : L} (hXY : X ≠ Y) (hX : ∃ m ∈ t.leafSetAt (v ++ [false]), ℓ.label m = X)
    (hY : ∃ n ∈ t.leafSetAt (v ++ [true]), ℓ.label n = Y) :
    (ℓ.isArt X = true → ℓ.isArt Y = true →
        Av ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) * cnt ℓ Y (t.leafSetAt (v ++ [true])) *
          gXY ℓ X Y (t.leafSetAbove v)) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = true →
        Av ℓ t v X Y = cnt ℓ Y (t.leafSetAt (v ++ [true])) * gY ℓ Y (t.leafSetAbove v)) ∧
      (ℓ.isArt X = true → ℓ.isArt Y = false →
        Av ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) * gY ℓ X (t.leafSetAbove v)) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = false → Av ℓ t v X Y = g0 ℓ (t.leafSetAbove v)) := by
  obtain ⟨x0, hx0, hx0X⟩ := hX
  obtain ⟨y0, hy0, hy0Y⟩ := hY
  -- the leaves below `v` are not above it
  have habove : ∀ b : Bool, ∀ x ∈ t.leafSetAt (v ++ [b]), x ∉ t.leafSetAbove v :=
    fun b x hx h => (Finset.mem_sdiff.1 h).2
      (fdn_leafSetAt_subset_of_prefix t (List.prefix_append _ _) hx)
  rw [cor_Av ht]
  refine ⟨fun hXa hYa => ?_, fun hXa hYa => ?_, fun hXa hYa => ?_, fun hXa hYa => ?_⟩
  · rw [pairWeight_pair_eq_gXY hℓ hXa hYa hXY]
  · rw [cor_cnt_singleton hℓ hXa hx0 hx0X, one_mul,
      pairWeight_insert_of_not_mem ℓ (cor_label_ne hℓ hXa hx0X (habove false x0 hx0)),
      pairWeight_singleton_eq_gY hℓ hYa]
  · rw [cor_cnt_singleton hℓ hYa hy0 hy0Y, mul_one, Finset.pair_comm,
      pairWeight_insert_of_not_mem ℓ (cor_label_ne hℓ hYa hy0Y (habove true y0 hy0)),
      pairWeight_singleton_eq_gY hℓ hXa]
  · rw [cor_cnt_singleton hℓ hXa hx0 hx0X, cor_cnt_singleton hℓ hYa hy0 hy0Y, one_mul, one_mul,
      pairWeight_insert_of_not_mem ℓ (cor_label_ne hℓ hXa hx0X (habove false x0 hx0)),
      cor_pairWeight_singleton (cor_label_ne hℓ hYa hy0Y (habove true y0 hy0)), lemma1 hℓ]

/-- **Lemma 5** (`supp:lem5`): `B[X, Y] = ∑_{v ∈ V(T)} (A_v[X, Y] + L_v[X, Y] + R_v[X, Y] +
A_v[Y, X] + L_v[Y, X] + R_v[Y, X])`. -/
theorem lemma5 (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    bad ℓ t X Y = ∑ v ∈ t.internalVertices,
      (Av ℓ t v X Y + Lv ℓ t v X Y + Rv ℓ t v X Y + Av ℓ t v Y X + Lv ℓ t v Y X + Rv ℓ t v Y X) := by
  rw [(supp_equation3 ht hXY).2]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Bv_eq ht, Bv_eq ht]
  ring

/-! ### Lemma 6 -/

/-- The quartets on four leaves `m, n, z, w` with `M = X`, `N = Y` and `Z ≠ W ≠ X ≠ Y` add to
`G[X, Y]` or to `B[X, Y]`, as exactly one of the three quartet trees on them is displayed:
`G[X, Y] + B[X, Y] = c_X c_Y ∑_{z, w : Z ≠ W ≠ X ≠ Y} I(z) I(w)`. -/
private theorem cor_good_add_bad (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    good ℓ t X Y + bad ℓ t X Y =
      cnt ℓ X t.leafSet * cnt ℓ Y t.leafSet * pairWeight ℓ {X, Y} t.leafSet := by
  have hpt : ∀ m ∈ t.leafSet, ∀ n ∈ t.leafSet, ∀ z ∈ t.leafSet, ∀ w ∈ t.leafSet,
      ((if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
          ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧
          (t.Displays m z n w ∨ t.Displays m w n z)
        then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0) +
      (if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
          ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ t.Displays m n z w
        then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0)) =
      (if ℓ.label m = X then ℓ.imp m else 0) * ((if ℓ.label n = Y then ℓ.imp n else 0) *
        (if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ ({X, Y} : Finset L) ∧
          ℓ.label w ∉ ({X, Y} : Finset L) then ℓ.imp z * ℓ.imp w else 0)) := by
    intro m hm n hn z hz w hw
    have hmem : ∀ {D : L}, D ∉ ({X, Y} : Finset L) ↔ D ≠ X ∧ D ≠ Y := by
      intro D
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases hC : ℓ.label m = X ∧ ℓ.label n = Y ∧ (ℓ.label z ≠ ℓ.label w ∧
        ℓ.label z ∉ ({X, Y} : Finset L) ∧ ℓ.label w ∉ ({X, Y} : Finset L))
    · obtain ⟨hmX, hnY, hc⟩ := hC
      obtain ⟨hzm, hzn, hwm, hwn, hzw⟩ := cor_ne_of_labels hmX hnY hc.1 hc.2.1 hc.2.2
      obtain ⟨hzX, hzY⟩ := hmem.1 hc.2.1
      obtain ⟨hwX, hwY⟩ := hmem.1 hc.2.2
      have hmn : m ≠ n := fun e => hXY (hmX.symm.trans (by rw [e, hnY]))
      have h4 : ({m, n, z, w} : Finset S).card = 4 := by
        have h1 : m ∉ ({n, z, w} : Finset S) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hmn, hzm.symm, hwm.symm⟩
        have h2 : n ∉ ({z, w} : Finset S) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hzn.symm, hwn.symm⟩
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_pair hzw]
      obtain ⟨h1, h2, h3, -⟩ := displays_trichotomy ht (mem_leafSet.1 hm) (mem_leafSet.1 hn)
        (mem_leafSet.1 hz) (mem_leafSet.1 hw) h4
      rw [ite_eq_left hmX, ite_eq_left hnY, ite_eq_left hc]
      by_cases hb : t.Displays m n z w
      · rw [ite_eq_right fun h => h.2.2.2.2.2.2.2.elim (fun h' => h2 ⟨hb, h'⟩)
            (fun h' => h3 ⟨hb, h'⟩),
          ite_eq_left ⟨hmX, hnY, hc.1, hzX, hzY, hwX, hwY, hb⟩]
        ring
      · rw [ite_eq_left ⟨hmX, hnY, hc.1, hzX, hzY, hwX, hwY, h1.resolve_left hb⟩,
          ite_eq_right fun h => hb h.2.2.2.2.2.2.2]
        ring
    · have hC' : ∀ {P : Prop}, ¬ (ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧
          ℓ.label z ≠ X ∧ ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ P) :=
        fun h => hC ⟨h.1, h.2.1, h.2.2.1, hmem.2 ⟨h.2.2.2.1, h.2.2.2.2.1⟩,
          hmem.2 ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩⟩
      rw [ite_eq_right hC', ite_eq_right hC', zero_add]
      by_cases hmX : ℓ.label m = X
      · by_cases hnY : ℓ.label n = Y
        · rw [ite_eq_right fun hc => hC ⟨hmX, hnY, hc⟩]
          ring
        · rw [ite_eq_right hnY]
          ring
      · rw [ite_eq_right hmX]
        ring
  rw [good, bad, ← add_div]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn =>
    Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => hpt m hm n hn z hz w hw]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [cnt, cnt, Finset.sum_filter, Finset.sum_filter, pairWeight]
  ring

/-- Removing the leaf `y` of a singleton: `c₀` decreases by 1, and `c_D` for the other labels,
`G₁` and `G₂` do not change. -/
private theorem cor_erase_singleton {s : Finset S} {y : S} (hy : y ∈ s)
    (hya : ℓ.isArt (ℓ.label y) = false) :
    c0 ℓ (s.erase y) = c0 ℓ s - 1 ∧ (∀ D, D ≠ ℓ.label y → cnt ℓ D (s.erase y) = cnt ℓ D s) ∧
      G1 ℓ (s.erase y) = G1 ℓ s ∧ G2 ℓ (s.erase y) = G2 ℓ s := by
  have hcnt : ∀ D, D ≠ ℓ.label y → cnt ℓ D (s.erase y) = cnt ℓ D s := by
    intro D hD
    rw [cnt, cnt, Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp [Ne.symm hD]
  have hart : artIn ℓ (s.erase y) = artIn ℓ s := by
    rw [artIn, artIn, Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp [hya]
  have hcntA : ∀ D ∈ artIn ℓ s, cnt ℓ D (s.erase y) = cnt ℓ D s := by
    intro D hD
    refine hcnt D fun e => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hD
    have := (Finset.mem_filter.1 hm).2
    rw [e, hya] at this
    exact Bool.false_ne_true this
  refine ⟨?_, hcnt, ?_, ?_⟩
  · rw [c0, c0, Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hy, hya⟩)]
  · rw [G1, G1, hart]
    exact Finset.sum_congr rfl hcntA
  · rw [G2, G2, hart]
    exact Finset.sum_congr rfl fun D hD => by rw [hcntA D hD]

/-- The pairs with a label in `E` do not count: removing a leaf labelled in `E` changes
nothing. -/
private theorem cor_pairWeight_erase {E : Finset L} {s : Finset S} {y : S} (hy : ℓ.label y ∈ E) :
    pairWeight ℓ E (s.erase y) = pairWeight ℓ E s := by
  unfold pairWeight
  congr 1
  rw [Finset.sum_erase]
  · refine Finset.sum_congr rfl fun z _ => Finset.sum_erase _ ?_
    simp [hy]
  · refine Finset.sum_eq_zero fun w _ => ?_
    simp [hy]

/-- **Lemma 6** (`supp:lem6`, Eq. 17): `G[X, Y] + B[X, Y] = g_{X,Y}[r] c_X[r] c_Y[r]` at the root `r`
for artificial taxa `X ≠ Y`; for a singleton, "set `c_X[r] = 1` ... compute `g_{X,Y}[r]` by setting
`c_X[r]` to 0 and subtracting 1 from `c₀[r]`", the formulas of Algorithm 3. The singletons are
taxa of the gene tree (no missing data). -/
theorem lemma6 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y)
    (hXs : ℓ.isArt X = false → ∃ x ∈ t.leafSet, ℓ.label x = X)
    (hYs : ℓ.isArt Y = false → ∃ y ∈ t.leafSet, ℓ.label y = Y) :
    let r := t.leafSet
    (ℓ.isArt X = true → ℓ.isArt Y = true →
        good ℓ t X Y + bad ℓ t X Y = gXY ℓ X Y r * cnt ℓ X r * cnt ℓ Y r) ∧
      (ℓ.isArt X = true → ℓ.isArt Y = false →
        good ℓ t X Y + bad ℓ t X Y =
          (((c0 ℓ r - 1).choose 2 : ℝ) + ((c0 ℓ r - 1 : ℕ) : ℝ) * (G1 ℓ r - cnt ℓ X r) +
            ((G1 ℓ r - cnt ℓ X r) ^ 2 - (G2 ℓ r - cnt ℓ X r ^ 2)) / 2) * cnt ℓ X r) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = true →
        good ℓ t X Y + bad ℓ t X Y =
          (((c0 ℓ r - 1).choose 2 : ℝ) + ((c0 ℓ r - 1 : ℕ) : ℝ) * (G1 ℓ r - cnt ℓ Y r) +
            ((G1 ℓ r - cnt ℓ Y r) ^ 2 - (G2 ℓ r - cnt ℓ Y r ^ 2)) / 2) * cnt ℓ Y r) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = false →
        good ℓ t X Y + bad ℓ t X Y =
          ((c0 ℓ r - 2).choose 2 : ℝ) + ((c0 ℓ r - 2 : ℕ) : ℝ) * G1 ℓ r +
            (G1 ℓ r ^ 2 - G2 ℓ r) / 2) := by
  dsimp only
  have hr := cor_good_add_bad (ℓ := ℓ) ht hXY
  refine ⟨fun hXa hYa => ?_, fun hXa hYa => ?_, fun hXa hYa => ?_, fun hXa hYa => ?_⟩
  · rw [hr, pairWeight_pair_eq_gXY hℓ hXa hYa hXY]
    ring
  · -- `Y` a singleton: `c_Y[r] = 1`, and `g_{X,Y}[r]` is `g_X` without the leaf `y`
    obtain ⟨y, hy, hyY⟩ := hYs hYa
    have hya : ℓ.isArt (ℓ.label y) = false := by rw [hyY]; exact hYa
    obtain ⟨hc0, hcnt, hG1, hG2⟩ := cor_erase_singleton (ℓ := ℓ) hy hya
    rw [hr, cor_cnt_singleton hℓ hYa hy hyY, Finset.pair_comm,
      ← cor_pairWeight_erase (E := {Y, X}) (s := t.leafSet) (y := y) (by simp [hyY]),
      pairWeight_insert_of_not_mem ℓ (cor_label_ne hℓ hYa hyY (Finset.notMem_erase y _)),
      pairWeight_singleton_eq_gY hℓ hXa, gY, hc0, hcnt X (by rw [hyY]; exact hXY), hG1, hG2]
    ring
  · -- `X` a singleton: `c_X[r] = 1`, and `g_{X,Y}[r]` is `g_Y` without the leaf `x`
    obtain ⟨x, hx, hxX⟩ := hXs hXa
    have hxa : ℓ.isArt (ℓ.label x) = false := by rw [hxX]; exact hXa
    obtain ⟨hc0, hcnt, hG1, hG2⟩ := cor_erase_singleton (ℓ := ℓ) hx hxa
    rw [hr, cor_cnt_singleton hℓ hXa hx hxX,
      ← cor_pairWeight_erase (E := {X, Y}) (s := t.leafSet) (y := x) (by simp [hxX]),
      pairWeight_insert_of_not_mem ℓ (cor_label_ne hℓ hXa hxX (Finset.notMem_erase x _)),
      pairWeight_singleton_eq_gY hℓ hYa, gY, hc0, hcnt Y (by rw [hxX]; exact hXY.symm), hG1, hG2]
    ring
  · -- both singletons: Lemma 2 ("see Lemma 2 for details")
    obtain ⟨x, hx, rfl⟩ := hXs hXa
    obtain ⟨y, hy, rfl⟩ := hYs hYa
    exact lemma2 hℓ ht (mem_leafSet.1 hx) (mem_leafSet.1 hy) hXa hYa fun e => hXY (by rw [e])

end TreeQmc
