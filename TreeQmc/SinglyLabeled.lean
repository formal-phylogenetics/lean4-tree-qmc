module

public import TreeQmc.QuartetGraph

/-!
# The bad edges of a singly labeled gene tree

Han, Molloy 2023, Methods, "Idea behind efficient quartet graph construction" and "Computing the bad
edges given a singly labeled gene tree", Fig. 6. Here every species is its own label, with
importance 1 (`Labelling.trivial`), so that `bad` and `good` count quartets.

The paper's gene tree `T` is unrooted. It is given here by a rooting (`Phylogenetics.GeneTree`),
which displays the same quartets as the unrooted tree (`GeneTree.displays_iff_displays_unroot`);
the paper itself roots `T` "arbitrarily" for Eqs. 6-10. Deleting the path between the leaves `x`
and `y` leaves the subtrees `GeneTree.pathForest t x y`, in order from `x` to `y`.

* `main_path_partition`: every other leaf is in exactly one of these subtrees;
  `main_path`: for `w` in the `i`-th and `z` in the `j`-th, `T` displays `x, w | z, y` if `i < j`,
  `x, y | w, z` if `i = j` and `x, z | w, y` if `i > j`; `main_siblings_iff`: `x, y` are siblings
  exactly when `w, z` are in the same subtree.
* `main_bad_sum`: `B[X, Y] = ∑_i C(|t_i|, 2)`; with the weights of a multilabeled gene tree, for
  singletons `X, Y`, `B[X, Y] = ∑_i ∑_{z, w ∈ t_i : Z ≠ W} I(z) I(w)` (`bad_eq_sum_pathForest`,
  for Eq. 12).
* `main_good_from_bad`: `G[X, Y] = C(n - 2, 2) - B[X, Y]`.
* `equation6`: `B[X, Y] = A[X, Y] + L[X, Y] + R[X, Y]`, the sum of `main_bad_sum` regrouped into the
  subtree above `lca(x, y)` and the subtrees off the paths down to `x` and to `y`
  (`sum_pathForest`), with `A`, `L`, `R` given by Eqs. 8-10, from `c[v]` and the prefixes `p[v]`
  (Eq. 7, `equation7`).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

variable {S : Type*} [DecidableEq S] {t : GeneTree S}

/-- `c[v]`: the number of taxa below the vertex `v`. -/
def leafCount (t : GeneTree S) (v : List Bool) : ℕ := (t.leafSetAt v).card

/-- `p[v]` (Eq. 7): the number of ways to select two taxa from the same subtree, over the subtrees
off the path from the root to `v`. -/
def prefixCount (t : GeneTree S) (v : List Bool) : ℝ :=
  t.pathSum (fun s => ((s.card.choose 2 : ℕ) : ℝ)) v

/-! ### The subtrees off a path -/

/-- The turn at depth `i` of a path that is longer than `i`. -/
private lemma sl_getD_eq {u : List Bool} {i : ℕ} (hi : i < u.length) : u.getD i false = u[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The path to the vertex at depth `i` of the path `u`, followed by the next turn of `u`, is a
prefix of `u`. -/
private lemma sl_take_append_getD_prefix {u : List Bool} {i : ℕ} (hi : i < u.length) :
    u.take i ++ [u.getD i false] <+: u :=
  ⟨u.drop (i + 1), by
    rw [sl_getD_eq hi, List.append_assoc, List.singleton_append,
      ← List.drop_eq_getElem_cons hi, List.take_append_drop]⟩

/-- The subtree off the path to a leaf, at a vertex of the path other than the leaf, has a
leaf. -/
private lemma sl_offChild_nonempty {m : S} (hm : m ∈ t.leaves) {i : ℕ}
    (hi : i < (t.addrOf m).length) : (t.leafSetAt (offChild (t.addrOf m) i)).Nonempty := by
  have h := subtreeAt_addrOf hm
  have hsplit : t.addrOf m = (t.addrOf m).take i ++
      ((t.addrOf m).getD i false :: (t.addrOf m).drop (i + 1)) := by
    rw [sl_getD_eq hi, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [hsplit, subtreeAt_append] at h
  rcases hs : t.subtreeAt ((t.addrOf m).take i) with _ | s
  · rw [hs] at h
    simp at h
  · rw [hs, Option.bind_some] at h
    cases s with
    | leaf z => simp [subtreeAt] at h
    | node l r =>
      unfold offChild
      cases (t.addrOf m).getD i false
      · rw [Bool.not_false, leafSetAt_right hs]
        exact nonempty_leafSet r
      · rw [Bool.not_true, leafSetAt_left hs]
        exact nonempty_leafSet l

/-- The root of the subtree off the path `u` at depth `i`, below the vertex `a`, is in `P(a, u)`. -/
private lemma sl_offChild_mem_offPath {a u : List Bool} {i : ℕ} (hai : a.length ≤ i)
    (hi : i < u.length) : offChild u i ∈ offPath a u :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hai⟩)

/-- The two children of a vertex have no common leaf. -/
private lemma sl_disjoint_children (ht : t.leaves.Nodup) (v : List Bool) (b : Bool) :
    Disjoint (t.leafSetAt (v ++ [b])) (t.leafSetAt (v ++ [!b])) := by
  cases b
  · exact disjoint_leafSetAt_children ht v
  · exact (disjoint_leafSetAt_children ht v).symm

/-- The subtree off the path `u` at depth `i` has no leaf below a deeper vertex of `u`. -/
private lemma sl_disjoint_offChild_take (ht : t.leaves.Nodup) {u : List Bool} {i j : ℕ}
    (hi : i < u.length) (hij : i < j) :
    Disjoint (t.leafSetAt (offChild u i)) (t.leafSetAt (u.take j)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  refine not_mem_leafSetAt_both_children ht (p := u.take i) (b := u.getD i false) ?_
    (List.prefix_refl _) hz' hz
  refine List.prefix_of_prefix_length_le (sl_take_append_getD_prefix hi) (List.take_prefix j u) ?_
  simp only [List.length_append, List.length_take, List.length_singleton]
  omega

/-- The vertices at depth at least `|a|` of the path to a leaf `m` below `a` are under `a`, and have
`m` below them. -/
private lemma sl_take_sub (ht : t.leaves.Nodup) {a : List Bool} {m : S} (hm : m ∈ t.leafSetAt a)
    {j : ℕ} (hj : a.length ≤ j) :
    m ∈ t.leafSetAt ((t.addrOf m).take j) ∧
      t.leafSetAt ((t.addrOf m).take j) ⊆ t.leafSetAt a := by
  obtain ⟨hmt, ham⟩ := (mem_leafSetAt_iff ht).1 hm
  refine ⟨(mem_leafSetAt_iff ht).2 ⟨hmt, List.take_prefix j _⟩,
    leafSetAt_subset_of_prefix t
      (List.prefix_of_prefix_length_le ham (List.take_prefix j _) ?_)⟩
  have := ham.length_le
  simp only [List.length_take]
  omega

/-- The subtrees left by deleting the path between `x` and `y`: those off the path from `x` up to
the child of `lca(x, y)`, the subtree above `lca(x, y)` if it has leaves, and those off the path
from the other child down to `y`. -/
private lemma sl_mem_pathForest {x y : S} {F : Finset S} :
    F ∈ t.pathForest x y ↔
      (∃ i, (t.lca x y).length + 1 ≤ i ∧ i < (t.addrOf x).length ∧
          t.leafSetAt (offChild (t.addrOf x) i) = F) ∨
        (¬ t.leafSetAbove (t.lca x y) = ∅ ∧ F = t.leafSetAbove (t.lca x y)) ∨
        (∃ i, (t.lca x y).length + 1 ≤ i ∧ i < (t.addrOf y).length ∧
          t.leafSetAt (offChild (t.addrOf y) i) = F) := by
  have key : ∀ s n i : ℕ, (s ≤ i ∧ i < s + (n - s)) ↔ (s ≤ i ∧ i < n) := by
    intro s n i
    omega
  simp only [pathForest, List.mem_append, List.mem_map, List.mem_reverse, List.mem_range'_1, key,
    and_assoc]
  by_cases h : t.leafSetAbove (t.lca x y) = ∅ <;> simp [h, or_assoc]

/-- Each subtree off the path between `x` and `y` has leaves, all other than `x` and `y`. -/
private lemma sl_pathForest_props (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    ∀ F ∈ t.pathForest x y, x ∉ F ∧ y ∉ F ∧ F.Nonempty ∧ F ⊆ t.leafSet := by
  obtain ⟨-, b, hxb, hyb⟩ := lca_spec ht hx hy hxy
  have hxv := leafSetAt_subset_of_prefix t (List.prefix_append _ _) hxb
  have hyv := leafSetAt_subset_of_prefix t (List.prefix_append _ _) hyb
  have hd := sl_disjoint_children ht (t.lca x y) b
  intro F hF
  rcases sl_mem_pathForest.1 hF with ⟨i, h1, h2, rfl⟩ | ⟨hne, rfl⟩ | ⟨i, h1, h2, rfl⟩
  · obtain ⟨hsub, hxF⟩ := leafSetAt_offPath_subset ht hxb
      (sl_offChild_mem_offPath (a := t.lca x y ++ [b]) (by simpa using h1) h2)
    exact ⟨hxF, fun hyF => Finset.disjoint_left.1 hd (hsub hyF) hyb, sl_offChild_nonempty hx h2,
      leafSetAt_subset t _⟩
  · exact ⟨fun h => (Finset.mem_sdiff.1 h).2 hxv, fun h => (Finset.mem_sdiff.1 h).2 hyv,
      Finset.ne_empty_iff_nonempty.1 hne, Finset.sdiff_subset⟩
  · obtain ⟨hsub, hyF⟩ := leafSetAt_offPath_subset ht hyb
      (sl_offChild_mem_offPath (a := t.lca x y ++ [!b]) (by simpa using h1) h2)
    exact ⟨fun hxF => Finset.disjoint_left.1 hd hxb (hsub hxF), hyF, sl_offChild_nonempty hy h2,
      leafSetAt_subset t _⟩

/-- Every leaf other than `x` and `y` is in a subtree off the path between them. -/
private lemma sl_pathForest_cover (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) {z : S} (hz : z ∈ t.leaves) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ F ∈ t.pathForest x y, z ∈ F := by
  obtain ⟨hint, b, hxb, hyb⟩ := lca_spec ht hx hy hxy
  by_cases hzv : z ∈ t.leafSetAt (t.lca x y)
  · have hz2 : z ∈ t.leafSetAt (t.lca x y ++ [b]) ∨ z ∈ t.leafSetAt (t.lca x y ++ [!b]) := by
      rw [leafSetAt_eq_union hint, Finset.mem_union] at hzv
      cases b
      · exact hzv
      · exact hzv.symm
    rcases hz2 with h | h
    · have h' : z ∈ (t.leafSetAt (t.lca x y ++ [b])).erase x := Finset.mem_erase.2 ⟨hzx, h⟩
      rw [leafSetAt_erase_eq_biUnion ht hxb, Finset.mem_biUnion] at h'
      obtain ⟨u, hu, hzu⟩ := h'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      exact ⟨_, sl_mem_pathForest.2 (Or.inl ⟨i, by simpa using hi2, Finset.mem_range.1 hi1, rfl⟩),
        hzu⟩
    · have h' : z ∈ (t.leafSetAt (t.lca x y ++ [!b])).erase y := Finset.mem_erase.2 ⟨hzy, h⟩
      rw [leafSetAt_erase_eq_biUnion ht hyb, Finset.mem_biUnion] at h'
      obtain ⟨u, hu, hzu⟩ := h'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      exact ⟨_, sl_mem_pathForest.2 (Or.inr (Or.inr ⟨i, by simpa using hi2,
        Finset.mem_range.1 hi1, rfl⟩)), hzu⟩
  · have hza : z ∈ t.leafSetAbove (t.lca x y) := Finset.mem_sdiff.2 ⟨mem_leafSet.2 hz, hzv⟩
    exact ⟨_, sl_mem_pathForest.2 (Or.inr (Or.inl ⟨Finset.ne_empty_of_mem hza, rfl⟩)), hza⟩

/-- Of two subtrees off the path between `x` and `y`, in order from `x` to `y`, the first is under
a vertex that has `x` below it but neither `y` nor the leaves of the second, or the second is under
a vertex that has `y` below it but neither `x` nor the leaves of the first. -/
private lemma sl_pathForest_pairwise (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    (t.pathForest x y).Pairwise fun F G =>
      (∃ p, x ∈ t.leafSetAt p ∧ y ∉ t.leafSetAt p ∧ F ⊆ t.leafSetAt p ∧
          Disjoint G (t.leafSetAt p)) ∨
        (∃ p, y ∈ t.leafSetAt p ∧ x ∉ t.leafSetAt p ∧ G ⊆ t.leafSetAt p ∧
          Disjoint F (t.leafSetAt p)) := by
  obtain ⟨-, b, hxb, hyb⟩ := lca_spec ht hx hy hxy
  have hd := sl_disjoint_children ht (t.lca x y) b
  have habove : ∀ c : Bool,
      Disjoint (t.leafSetAbove (t.lca x y)) (t.leafSetAt (t.lca x y ++ [c])) := fun c =>
    Disjoint.mono_right (leafSetAt_subset_of_prefix t (List.prefix_append _ _))
      Finset.sdiff_disjoint
  have hlen : ∀ c : Bool, (t.lca x y ++ [c]).length = (t.lca x y).length + 1 := fun c => by simp
  simp only [pathForest, List.pairwise_append, List.pairwise_map, List.pairwise_reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem
      (fun {i j} hi hj hij => Or.inl ⟨(t.addrOf x).take j, ?_, ?_, ?_, ?_⟩)
      List.pairwise_lt_range'
    · rw [List.mem_range'_1] at hj
      exact (sl_take_sub ht hxb (j := j) (by rw [hlen]; omega)).1
    · rw [List.mem_range'_1] at hj
      exact fun h => Finset.disjoint_left.1 hd
        ((sl_take_sub ht hxb (j := j) (by rw [hlen]; omega)).2 h) hyb
    · exact leafSetAt_subset_of_prefix t (List.prefix_append _ _)
    · rw [List.mem_range'_1] at hi
      exact sl_disjoint_offChild_take ht (by omega) hij
  · split_ifs <;> simp
  · intro F hF G hG
    simp only [List.mem_map, List.mem_reverse, List.mem_range'_1] at hF
    obtain ⟨i, hi, rfl⟩ := hF
    have hG' : G = t.leafSetAbove (t.lca x y) := by
      split_ifs at hG <;> simp_all
    subst hG'
    refine Or.inl ⟨_, hxb, fun h => Finset.disjoint_left.1 hd h hyb,
      (leafSetAt_offPath_subset ht hxb
        (sl_offChild_mem_offPath (by rw [hlen]; omega) (by omega))).1, habove b⟩
  · refine List.Pairwise.imp_of_mem
      (fun {i j} hi hj hij => Or.inr ⟨(t.addrOf y).take j, ?_, ?_, ?_, ?_⟩)
      List.pairwise_lt_range'
    · rw [List.mem_range'_1] at hj
      exact (sl_take_sub ht hyb (j := j) (by rw [hlen]; omega)).1
    · rw [List.mem_range'_1] at hj
      exact fun h => Finset.disjoint_left.1 hd hxb
        ((sl_take_sub ht hyb (j := j) (by rw [hlen]; omega)).2 h)
    · exact leafSetAt_subset_of_prefix t (List.prefix_append _ _)
    · rw [List.mem_range'_1] at hi
      exact sl_disjoint_offChild_take ht (by omega) hij
  · intro F hF G hG
    simp only [List.mem_map, List.mem_range'_1] at hG
    obtain ⟨i, hi, rfl⟩ := hG
    refine Or.inr ⟨_, hyb, fun h => Finset.disjoint_left.1 hd hxb h,
      (leafSetAt_offPath_subset ht hyb
        (sl_offChild_mem_offPath (by rw [hlen]; omega) (by omega))).1, ?_⟩
    rw [List.mem_append] at hF
    rcases hF with hF | hF
    · simp only [List.mem_map, List.mem_reverse, List.mem_range'_1] at hF
      obtain ⟨k, hk, rfl⟩ := hF
      exact Disjoint.mono_left (leafSetAt_offPath_subset ht hxb
        (sl_offChild_mem_offPath (by rw [hlen]; omega) (by omega))).1 hd
    · have hF' : F = t.leafSetAbove (t.lca x y) := by
        split_ifs at hF <;> simp_all
      subst hF'
      exact habove _

/-- Two leaves of one subtree off the path between `x` and `y` form a cherry of the quartet with
`x, y`: the rooted form of `main:path` for `i = j`, from `displays_iff_of_lca` at
`lca(x, y)`. -/
private lemma sl_displays_of_mem_same (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) {F : Finset S} (hF : F ∈ t.pathForest x y) {w z : S}
    (hw : w ∈ F) (hz : z ∈ F) (hwz : w ≠ z) : t.Displays x y w z := by
  obtain ⟨hxF, hyF, -, hFs⟩ := sl_pathForest_props ht hx hy hxy F hF
  have hwt : w ∈ t.leaves := mem_leafSet.1 (hFs hw)
  have hzt : z ∈ t.leaves := mem_leafSet.1 (hFs hz)
  have hwx : w ≠ x := fun h => hxF (h ▸ hw)
  have hwy : w ≠ y := fun h => hyF (h ▸ hw)
  have hzx : z ≠ x := fun h => hxF (h ▸ hz)
  have hzy : z ≠ y := fun h => hyF (h ▸ hz)
  obtain ⟨-, b, hxb, hyb⟩ := lca_spec ht hx hy hxy
  have hlen : ∀ c : Bool, (t.lca x y ++ [c]).length = (t.lca x y).length + 1 := fun c => by simp
  cases b
  · rw [displays_iff_of_lca ht hxb hyb hwt hzt hwx hwy hzx hzy hwz]
    rcases sl_mem_pathForest.1 hF with ⟨i, h1, h2, rfl⟩ | ⟨-, rfl⟩ | ⟨i, h1, h2, rfl⟩
    · exact Or.inr (Or.inl ⟨_, sl_offChild_mem_offPath (by rw [hlen]; exact h1) h2, hw, hz⟩)
    · exact Or.inl ⟨hw, hz⟩
    · exact Or.inr (Or.inr ⟨_, sl_offChild_mem_offPath (by rw [hlen]; exact h1) h2, hw, hz⟩)
  · rw [displays_swap_left, displays_iff_of_lca ht hyb hxb hwt hzt hwy hwx hzy hzx hwz]
    rcases sl_mem_pathForest.1 hF with ⟨i, h1, h2, rfl⟩ | ⟨-, rfl⟩ | ⟨i, h1, h2, rfl⟩
    · exact Or.inr (Or.inr ⟨_, sl_offChild_mem_offPath (by rw [hlen]; exact h1) h2, hw, hz⟩)
    · exact Or.inl ⟨hw, hz⟩
    · exact Or.inr (Or.inl ⟨_, sl_offChild_mem_offPath (by rw [hlen]; exact h1) h2, hw, hz⟩)

/-- A vertex with `a, b` below it and neither `c` nor `e` makes `a, b` a cherry of the quartet. -/
private lemma sl_displays_of_vertex {a b c e : S} (ha : a ∈ t.leaves) (hb : b ∈ t.leaves)
    (hc : c ∈ t.leaves) (he : e ∈ t.leaves) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) {p : List Bool} (hap : a ∈ t.leafSetAt p)
    (hbp : b ∈ t.leafSetAt p) (hcp : c ∉ t.leafSetAt p) (hep : e ∉ t.leafSetAt p) :
    t.Displays a b c e := by
  rw [displays_iff_geneTreeDisplays hab hac hae hbc hbe hce ha hb hc he, geneTreeDisplays,
    decide_eq_true_eq]
  exact ⟨_, mem_clusters_iff_leafSetAt.2 ⟨p, rfl, ⟨a, hap⟩⟩, Or.inl ⟨hap, hbp, hcp, hep⟩⟩

/-- The subtrees off the path between `x` and `y` are pairwise disjoint. -/
private lemma sl_pathForest_pairwise_disjoint (ht : t.leaves.Nodup) {x y : S}
    (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    (t.pathForest x y).Pairwise Disjoint :=
  (sl_pathForest_pairwise ht hx hy hxy).imp fun h => by
    rcases h with ⟨p, -, -, hF, hG⟩ | ⟨p, -, -, hG, hF⟩
    · exact hG.symm.mono_left hF
    · exact hF.mono_right hG

/-! ### Sums over pairs of leaves -/

/-- The ordered pairs of two elements of `A ⊆ s`. -/
theorem sum_sum_ite_mem (s A : Finset S) (hA : A ⊆ s) (F : S → S → ℝ) :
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
private lemma sl_sum_pairs {ι : Type*} (s : Finset S) (I : Finset ι) (T : ι → Finset S)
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
    _ = _ := Finset.sum_congr rfl fun i hi => sum_sum_ite_mem s (T i) (hT i hi) F

/-- The ordered pairs of two distinct elements of `A`: `2 C(|A|, 2)`. -/
private lemma sl_sum_ne (A : Finset S) :
    ∑ z ∈ A, ∑ w ∈ A, (if z ≠ w then (1 : ℝ) else 0) = 2 * ((A.card.choose 2 : ℕ) : ℝ) := by
  have h : ∀ z ∈ A, ∑ w ∈ A, (if z ≠ w then (1 : ℝ) else 0) = (A.card : ℝ) - 1 := by
    intro z hz
    rw [Finset.sum_boole, Finset.filter_ne, Finset.card_erase_of_mem hz,
      Nat.cast_sub (Finset.card_pos.2 ⟨z, hz⟩), Nat.cast_one]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Nat.cast_choose_two]
  ring

omit [DecidableEq S] in
/-- A sum over four leaves whose terms vanish unless the first two are `x` and `y`. -/
theorem sum_four_collapse {s : Finset S} {x y : S} (hx : x ∈ s) (hy : y ∈ s)
    (f : S → S → S → S → ℝ) (hf : ∀ m n z w, (m ≠ x ∨ n ≠ y) → f m n z w = 0) :
    ∑ m ∈ s, ∑ n ∈ s, ∑ z ∈ s, ∑ w ∈ s, f m n z w = ∑ z ∈ s, ∑ w ∈ s, f x y z w := by
  rw [Finset.sum_eq_single x (fun m _ hm => Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero
      fun z _ => Finset.sum_eq_zero fun w _ => hf m n z w (Or.inl hm)) (fun h => absurd hx h),
    Finset.sum_eq_single y (fun n _ hn => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero
      fun w _ => hf x n z w (Or.inr hn)) (fun h => absurd hy h)]

/-- Four distinct elements. -/
theorem card_insert_four {a b c e : S} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e) : ({a, b, c, e} : Finset S).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, hae]),
    Finset.card_insert_of_notMem (by simp [hbc, hbe]), Finset.card_pair hce]

omit [DecidableEq S] in
/-- The ordered pairs of species of `A` with distinct labels, weighted by `I(z) I(w)`: twice the
total weight of the unordered pairs, `2 ∑_{z, w ∈ A : Z ≠ W} I(z) I(w)`. -/
theorem sum_sum_label_ne {L : Type*} [DecidableEq L] (ℓ : Labelling S L) (A : Finset S) :
    ∑ z ∈ A, ∑ w ∈ A, (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) =
      2 * pairWeight ℓ ∅ A := by
  rw [pairWeight]
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  ring

/-- An indicator of `P ∧ Q`, as the indicator of `Q` of the indicator of `P`. -/
private lemma sl_ite_and_swap {P Q : Prop} [Decidable P] [Decidable Q] (c : ℝ) :
    (if P ∧ Q then c else 0) = if Q then (if P then c else 0) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- The subtrees off the path between `x` and `y`, regrouped as in Eq. 6: those off the path from
`lca(x, y)` down to `x`, the subtree above `lca(x, y)` and those off the path down to `y`, for a
function `g` of their leaf sets with `g ∅ = 0`. -/
theorem sum_pathForest (g : Finset S → ℝ) (hg : g ∅ = 0) (x y : S) :
    ((t.pathForest x y).map g).sum =
      ∑ u ∈ offPath (t.lca x y ++ [false]) (t.addrOf x), g (t.leafSetAt u) +
        g (t.leafSetAbove (t.lca x y)) +
        ∑ u ∈ offPath (t.lca x y ++ [true]) (t.addrOf y), g (t.leafSetAt u) := by
  have hside : ∀ (c : Bool) (M : List Bool),
      ((List.range' ((t.lca x y).length + 1) (M.length - ((t.lca x y).length + 1))).map
          fun i => g (t.leafSetAt (offChild M i))).sum =
        ∑ u ∈ offPath (t.lca x y ++ [c]) M, g (t.leafSetAt u) := by
    intro c M
    rw [← List.sum_toFinset _ List.nodup_range', offPath, Finset.sum_image]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_filter, Finset.mem_range,
        List.length_append, List.length_singleton]
      omega
    · intro i hi j hj hij
      have := congrArg List.length hij
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
      simp only [offChild, List.length_append, List.length_take, List.length_singleton] at this
      omega
  have habove : ((if t.leafSetAbove (t.lca x y) = ∅ then [] else [t.leafSetAbove (t.lca x y)]).map
      g).sum = g (t.leafSetAbove (t.lca x y)) := by
    split_ifs with h
    · simp [h, hg]
    · simp
  simp only [pathForest, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_map, Function.comp_def]
  rw [hside false, hside true, habove]

/-- `main:path` (partition): deleting the path between the distinct leaves `x` and `y` leaves
subtrees whose leaves are the other leaves, each in exactly one of them. -/
theorem main_path_partition (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    (∀ z ∈ t.leaves, z ≠ x → z ≠ y →
        ∃! i : Fin (t.pathForest x y).length, z ∈ (t.pathForest x y)[i]) ∧
      ∀ F ∈ t.pathForest x y, x ∉ F ∧ y ∉ F ∧ F.Nonempty ∧ F ⊆ t.leafSet := by
  have hdisj := sl_pathForest_pairwise_disjoint ht hx hy hxy
  refine ⟨fun z hz hzx hzy => ?_, sl_pathForest_props ht hx hy hxy⟩
  obtain ⟨F, hF, hzF⟩ := sl_pathForest_cover ht hx hy hxy hz hzx hzy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
  refine ⟨⟨i, hi⟩, hzF, fun j hj => ?_⟩
  rcases lt_trichotomy j.1 i with h | h | h
  · exact absurd hzF (Finset.disjoint_left.1 (List.pairwise_iff_getElem.1 hdisj _ _ j.2 hi h) hj)
  · exact Fin.ext h
  · exact absurd hzF (Finset.disjoint_right.1 (List.pairwise_iff_getElem.1 hdisj _ _ hi j.2 h) hj)

/-- **`main:path`.** "Let `w` and `z` be two leaves of subtrees `t_i` and `t_j`, respectively. Then,
`T` displays quartet `x, w | z, y` for `i < j`, quartet `x, y | w, z` for `i = j`, and quartet
`x, z | w, y` for `i > j`." -/
theorem main_path (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (hxy : x ≠ y) {i j : Fin (t.pathForest x y).length} {w z : S}
    (hw : w ∈ (t.pathForest x y)[i]) (hz : z ∈ (t.pathForest x y)[j]) (hwz : w ≠ z) :
    (i < j → t.Displays x w z y) ∧ (i = j → t.Displays x y w z) ∧
      (j < i → t.Displays x z w y) := by
  have hprops := sl_pathForest_props ht hx hy hxy
  -- `i < j`: a vertex on the path separates `x, w` from `z, y`
  have hlt : ∀ {i j : ℕ} (hi : i < (t.pathForest x y).length)
      (hj : j < (t.pathForest x y).length) {w z : S}, w ∈ (t.pathForest x y)[i] →
      z ∈ (t.pathForest x y)[j] → w ≠ z → i < j → t.Displays x w z y := by
    intro i j hi hj w z hw hz hwz hij
    obtain ⟨hxF, hyF, -, hFs⟩ := hprops _ (List.getElem_mem hi)
    obtain ⟨hxG, hyG, -, hGs⟩ := hprops _ (List.getElem_mem hj)
    have hwt : w ∈ t.leaves := mem_leafSet.1 (hFs hw)
    have hzt : z ∈ t.leaves := mem_leafSet.1 (hGs hz)
    have hxw : x ≠ w := fun h => hxF (h ▸ hw)
    have hxz : x ≠ z := fun h => hxG (h ▸ hz)
    have hwy : w ≠ y := fun h => hyF (h ▸ hw)
    have hzy : z ≠ y := fun h => hyG (h ▸ hz)
    rcases List.pairwise_iff_getElem.1 (sl_pathForest_pairwise ht hx hy hxy) i j hi hj hij with
      ⟨p, hxp, hyp, hFp, hGp⟩ | ⟨p, hyp, hxp, hGp, hFp⟩
    · exact sl_displays_of_vertex hx hwt hzt hy hxw hxz hxy hwz hwy hzy hxp (hFp hw)
        (Finset.disjoint_left.1 hGp hz) hyp
    · rw [displays_swap]
      exact sl_displays_of_vertex hzt hy hx hwt hzy hxz.symm hwz.symm hxy.symm hwy.symm hxw
        (hGp hz) hyp hxp (Finset.disjoint_left.1 hFp hw)
  refine ⟨fun hij => hlt i.2 j.2 hw hz hwz hij, fun hij => ?_,
    fun hji => hlt j.2 i.2 hz hw hwz.symm hji⟩
  subst hij
  exact sl_displays_of_mem_same ht hx hy hxy (List.getElem_mem i.2) hw hz hwz

/-- `main:path`: "`x, y` are siblings if and only if leaves `w, z` are in the same subtree off the
path from `x` to `y`". -/
theorem main_siblings_iff (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) {w z : S} (hw : w ∈ t.leaves) (hz : z ∈ t.leaves)
    (hwx : w ≠ x) (hwy : w ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hwz : w ≠ z) :
    t.Displays x y w z ↔ ∃ F ∈ t.pathForest x y, w ∈ F ∧ z ∈ F := by
  obtain ⟨hpart, -⟩ := main_path_partition ht hx hy hxy
  constructor
  · -- in different subtrees, `w, z` are on different sides of the quartet tree displayed
    intro hd
    obtain ⟨i, hwi, -⟩ := hpart w hw hwx hwy
    obtain ⟨j, hzj, -⟩ := hpart z hz hzx hzy
    obtain ⟨-, h1, h2, -⟩ := displays_trichotomy ht hx hy hw hz
      (card_insert_four hxy hwx.symm hzx.symm hwy.symm hzy.symm hwz)
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd ⟨hd, displays_swap_right.1 ((main_path ht hx hy hxy hwi hzj hwz).1 h)⟩ h1
    · exact ⟨_, List.getElem_mem i.2, hwi, hzj⟩
    · exact absurd ⟨hd, displays_swap_right.1 ((main_path ht hx hy hxy hwi hzj hwz).2.2 h)⟩ h2
  · rintro ⟨F, hF, hwF, hzF⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
    exact (main_path ht hx hy hxy (i := ⟨i, hi⟩) (j := ⟨i, hi⟩) hwF hzF hwz).2.1 rfl

/-- The subtrees off the path between `x` and `y` are distinct. -/
private lemma sl_pathForest_nodup (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) : (t.pathForest x y).Nodup :=
  (sl_pathForest_pairwise_disjoint ht hx hy hxy).imp_of_mem fun hF _ hd heq => by
    subst heq
    exact (sl_pathForest_props ht hx hy hxy _ hF).2.2.1.ne_empty
      ((Finset.disjoint_self_iff_empty _).1 hd)

/-- The pairs `{z, w}` of leaves other than `x, y` for which `T` displays `x, y | z, w` are the
pairs of two leaves of one subtree off the path between `x` and `y` (`main:path`): a sum over the
former, of a function `G` vanishing on equal leaves, is the sum over the subtrees of its sum over
their pairs. -/
private lemma sl_sum_displays (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) (G : S → S → ℝ) (hG : ∀ z, G z z = 0) :
    ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
        (if z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ t.Displays x y z w then G z w else 0) =
      ∑ F ∈ (t.pathForest x y).toFinset, ∑ z ∈ F, ∑ w ∈ F, G z w := by
  have hprops := sl_pathForest_props ht hx hy hxy
  have hdisj := sl_pathForest_pairwise_disjoint ht hx hy hxy
  have key : ∀ z ∈ t.leafSet, ∀ w ∈ t.leafSet,
      (if z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ t.Displays x y z w then G z w else 0) =
        if ∃ F ∈ (t.pathForest x y).toFinset, z ∈ F ∧ w ∈ F then G z w else 0 := by
    intro z hz w hw
    by_cases hzw : z = w
    · subst hzw
      simp [hG]
    · refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨hzx, hzy, hwx, hwy, hd⟩
        obtain ⟨F, hF, h1, h2⟩ := (main_siblings_iff ht hx hy hxy (mem_leafSet.1 hz)
          (mem_leafSet.1 hw) hzx hzy hwx hwy hzw).1 hd
        exact ⟨F, List.mem_toFinset.2 hF, h1, h2⟩
      · rintro ⟨F, hF, hzF, hwF⟩
        rw [List.mem_toFinset] at hF
        obtain ⟨hxF, hyF, -, -⟩ := hprops F hF
        have hzx : z ≠ x := fun h => hxF (h ▸ hzF)
        have hzy : z ≠ y := fun h => hyF (h ▸ hzF)
        have hwx : w ≠ x := fun h => hxF (h ▸ hwF)
        have hwy : w ≠ y := fun h => hyF (h ▸ hwF)
        exact ⟨hzx, hzy, hwx, hwy, (main_siblings_iff ht hx hy hxy (mem_leafSet.1 hz)
          (mem_leafSet.1 hw) hzx hzy hwx hwy hzw).2 ⟨F, hF, hzF, hwF⟩⟩
  rw [Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => key z hz w hw]
  exact sl_sum_pairs _ _ (fun F => F) (fun F hF => (hprops F (List.mem_toFinset.1 hF)).2.2.2)
    (fun F hF G hG hFG => hdisj.forall (List.mem_toFinset.1 hF) (List.mem_toFinset.1 hG) hFG) G

/-- **`main:bad-sum`.** "It follows that `B[X, Y]` can be computed by considering all ways of
selecting two other leaves from the same subtree for all subtrees on the path from `x` to `y`":
`B[X, Y] = ∑_i C(|t_i|, 2)`. -/
theorem main_bad_sum (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (hxy : x ≠ y) :
    bad (Labelling.trivial S) t x y =
      ((t.pathForest x y).map fun F => ((F.card.choose 2 : ℕ) : ℝ)).sum := by
  have hxs : x ∈ t.leafSet := mem_leafSet.2 hx
  have hys : y ∈ t.leafSet := mem_leafSet.2 hy
  unfold bad
  simp only [Labelling.trivial, id_eq, mul_one]
  rw [sum_four_collapse hxs hys]
  · simp only [true_and]
    rw [Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ =>
        sl_ite_and_swap (P := z ≠ w) 1,
      sl_sum_displays ht hx hy hxy _ fun z => by simp,
      Finset.sum_congr rfl fun F _ => sl_sum_ne F, ← Finset.mul_sum,
      ← List.sum_toFinset _ (sl_pathForest_nodup ht hx hy hxy)]
    ring
  · intro m n z w h
    exact ite_eq_right fun h' => h.elim (· h'.1) (· h'.2.1)

/-- **`main:bad-sum` with weights**, for a multilabeled gene tree (Methods, "Computing the bad
edges given a multilabeled gene tree"): for singletons `X, Y` labelling the leaves `x, y`,
`B[X, Y]` is the total weight `∑_{z, w ∈ t_i : Z ≠ W} I(z) I(w)` of the pairs of leaves with
distinct labels of one subtree `t_i` off the path between `x` and `y`. -/
theorem bad_eq_sum_pathForest {L : Type*} [DecidableEq L] {ℓ : Labelling S L}
    (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (hxa : ℓ.isArt (ℓ.label x) = false) (hya : ℓ.isArt (ℓ.label y) = false) (hxy : x ≠ y) :
    bad ℓ t (ℓ.label x) (ℓ.label y) = ((t.pathForest x y).map fun F => pairWeight ℓ ∅ F).sum := by
  have hxs : x ∈ t.leafSet := mem_leafSet.2 hx
  have hys : y ∈ t.leafSet := mem_leafSet.2 hy
  -- `X` and `Y` are singletons: they label only `x` and `y`, of importance 1
  have hlx : ∀ m, ℓ.label m = ℓ.label x → m = x := fun m h =>
    (hℓ.eq_of_label_eq x m hxa h.symm).symm
  have hly : ∀ m, ℓ.label m = ℓ.label y → m = y := fun m h =>
    (hℓ.eq_of_label_eq y m hya h.symm).symm
  have key : ∀ z ∈ t.leafSet, ∀ w ∈ t.leafSet,
      (if ℓ.label x = ℓ.label x ∧ ℓ.label y = ℓ.label y ∧ ℓ.label z ≠ ℓ.label w ∧
          ℓ.label z ≠ ℓ.label x ∧ ℓ.label z ≠ ℓ.label y ∧ ℓ.label w ≠ ℓ.label x ∧
          ℓ.label w ≠ ℓ.label y ∧ t.Displays x y z w
        then ℓ.imp x * ℓ.imp y * ℓ.imp z * ℓ.imp w else 0) =
        if z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ t.Displays x y z w then
          (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) else 0 := by
    intro z _ w _
    rw [hℓ.imp_eq_one x hxa, hℓ.imp_eq_one y hya, one_mul, one_mul, ← sl_ite_and_swap]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨-, -, hzw, hzx, hzy, hwx, hwy, hd⟩
      exact ⟨hzw, fun h => hzx (h ▸ rfl), fun h => hzy (h ▸ rfl), fun h => hwx (h ▸ rfl),
        fun h => hwy (h ▸ rfl), hd⟩
    · rintro ⟨hzw, hzx, hzy, hwx, hwy, hd⟩
      exact ⟨rfl, rfl, hzw, fun h => hzx (hlx z h), fun h => hzy (hly z h),
        fun h => hwx (hlx w h), fun h => hwy (hly w h), hd⟩
  unfold bad
  rw [sum_four_collapse hxs hys]
  · rw [Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => key z hz w hw,
      sl_sum_displays ht hx hy hxy _ fun z => by simp,
      Finset.sum_congr rfl fun F _ => sum_sum_label_ne ℓ F, ← Finset.mul_sum,
      ← List.sum_toFinset _ (sl_pathForest_nodup ht hx hy hxy)]
    ring
  · intro m n z w h
    exact ite_eq_right fun h' => h.elim (fun hm => hm (hlx m h'.1)) (fun hn => hn (hly n h'.2.1))

/-- **`main:good-from-bad`.** "We can easily compute the weight of the good edges if given the
weight of the bad edges by applying `G[X, Y] = C(n - 2, 2) - B[X, Y]`", for a gene tree with `n`
leaves. -/
theorem main_good_from_bad (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    good (Labelling.trivial S) t x y =
      (((t.leafSet.card - 2).choose 2 : ℕ) : ℝ) - bad (Labelling.trivial S) t x y := by
  have hxs : x ∈ t.leafSet := mem_leafSet.2 hx
  have hys : y ∈ t.leafSet := mem_leafSet.2 hy
  -- each pair `{z, w}` of other leaves gives exactly one of the three quartet trees with `x, y`
  have key : ∀ z ∈ t.leafSet, ∀ w ∈ t.leafSet,
      ((if z ≠ w ∧ z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ (t.Displays x z y w ∨ t.Displays x w y z)
          then (1 : ℝ) else 0) +
        if z ≠ w ∧ z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ t.Displays x y z w then (1 : ℝ) else 0) =
        if z ∈ t.leafSet \ {x, y} ∧ w ∈ t.leafSet \ {x, y} then
          (if z ≠ w then (1 : ℝ) else 0) else 0 := by
    intro z hz w hw
    by_cases hC : z ≠ w ∧ z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y
    · obtain ⟨hzw, hzx, hzy, hwx, hwy⟩ := hC
      have hzA : z ∈ t.leafSet \ {x, y} := by simp [hz, hzx, hzy]
      have hwA : w ∈ t.leafSet \ {x, y} := by simp [hw, hwx, hwy]
      obtain ⟨hor, h1, h2, -⟩ := displays_trichotomy ht hx hy (mem_leafSet.1 hz)
        (mem_leafSet.1 hw) (card_insert_four hxy hzx.symm hwx.symm hzy.symm hwy.symm hzw)
      by_cases hd : t.Displays x y z w
      · have hd1 : ¬ t.Displays x z y w := fun h => h1 ⟨hd, h⟩
        have hd2 : ¬ t.Displays x w y z := fun h => h2 ⟨hd, h⟩
        simp [hzA, hwA, hzw, hzx, hzy, hwx, hwy, hd, hd1, hd2]
      · have hd' := hor.resolve_left hd
        simp [hzA, hwA, hzw, hzx, hzy, hwx, hwy, hd, hd']
    · rw [ite_eq_right fun h => hC ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
        ite_eq_right fun h => hC ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, add_zero]
      split_ifs with hA hzw
      · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hA
        exact absurd ⟨hzw, hA.1.2.1, hA.1.2.2, hA.2.2.1, hA.2.2.2⟩ hC
      · rfl
      · rfl
  have hcard : (t.leafSet \ {x, y}).card = t.leafSet.card - 2 := by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hxs, hys]),
      Finset.card_pair hxy]
  rw [eq_sub_iff_add_eq]
  unfold good bad
  simp only [Labelling.trivial, id_eq, mul_one]
  rw [sum_four_collapse hxs hys, sum_four_collapse hxs hys]
  · simp only [true_and]
    rw [← add_div]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => key z hz w hw,
      sum_sum_ite_mem _ _ Finset.sdiff_subset, sl_sum_ne, hcard]
    ring
  all_goals
    intro m n z w h
    exact ite_eq_right fun h' => h.elim (· h'.1) (· h'.2.1)

/-- **Eq. 7** (`eq:7`): `p[v] = p[v.parent] + C(c[v.sibling], 2)`, after initializing `p[root] = 0`.
-/
theorem equation7 (t : GeneTree S) (v : List Bool) (b : Bool) :
    prefixCount t [] = 0 ∧
      prefixCount t (v ++ [b]) = prefixCount t v + ((leafCount t (v ++ [!b])).choose 2 : ℕ) :=
  ⟨pathSum_nil t _, pathSum_append_singleton t _ v b⟩

/-- **Eqs. 9 and 10** (`eq:9`): the number of ways of selecting two leaves from the same subtree,
over the subtrees off the path from `lca(x, y)` to the leaf `x` in its left subtree, is
`L[X, Y] = p[x] - p[lca(x, y).left]` (and the same on the right, for `R[X, Y]`). -/
theorem equation9 (ht : t.leaves.Nodup) {a : List Bool} {x : S} (hx : x ∈ t.leafSetAt a) :
    ∑ u ∈ offPath a (t.addrOf x), ((leafCount t u).choose 2 : ℝ) =
      prefixCount t (t.addrOf x) - prefixCount t a :=
  (pathSum_sub_pathSum t (fun s => ((s.card.choose 2 : ℕ) : ℝ))
    ((mem_leafSetAt_iff ht).1 hx).2).symm

/-- **Eqs. 6, 8, 9 and 10** (`eq:6`). After rooting `T` arbitrarily, with `x` below the left child
of `lca(x, y)`: `B[X, Y] = A[X, Y] + L[X, Y] + R[X, Y]`, where `A[X, Y] = C(n - c[lca(x, y)], 2)`
counts the pairs above `lca(x, y)` (Eq. 8), `L[X, Y] = p[x] - p[lca(x, y).left]` (Eq. 9) and
`R[X, Y] = p[y] - p[lca(x, y).right]` (Eq. 10). -/
theorem equation6 (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (hxy : x ≠ y) (hleft : x ∈ t.leafSetAt (t.lca x y ++ [false])) :
    bad (Labelling.trivial S) t x y =
      ((t.leafSet.card - leafCount t (t.lca x y)).choose 2 : ℝ) +
        (prefixCount t (t.addrOf x) - prefixCount t (t.lca x y ++ [false])) +
        (prefixCount t (t.addrOf y) - prefixCount t (t.lca x y ++ [true])) := by
  obtain ⟨-, b, hxb, hyb⟩ := lca_spec ht hx hy hxy
  have hyr : y ∈ t.leafSetAt (t.lca x y ++ [true]) := by
    cases b
    · exact hyb
    · exact absurd hxb (Finset.disjoint_left.1 (disjoint_leafSetAt_children ht _) hleft)
  -- `A[X, Y]`: the subtree above `lca(x, y)` has the `n - c[lca(x, y)]` other leaves
  have hA : (t.leafSetAbove (t.lca x y)).card = t.leafSet.card - leafCount t (t.lca x y) :=
    Finset.card_sdiff_of_subset (leafSetAt_subset t _)
  -- `L[X, Y]` and `R[X, Y]`: the subtrees off the paths from `lca(x, y)` down to `x` and `y`
  have hL := equation9 ht hleft
  have hR := equation9 ht hyr
  simp only [leafCount] at hL hR
  rw [main_bad_sum ht hx hy hxy, sum_pathForest _ (by simp) x y, hL, hR, hA]
  ring

end TreeQmc
