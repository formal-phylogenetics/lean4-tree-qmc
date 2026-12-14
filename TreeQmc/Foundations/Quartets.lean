module

public import TreeQmc.Foundations.Vertices
public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.AstralDP

/-!
# Quartets displayed by a rooted binary gene tree

What TREE-QMC's counting rests on (Han, Molloy 2023, Methods; Supplemental Materials, Lemmas 4 and
5), for a gene tree with distinct leaf labels:

* the symmetries of `Displays` (`displays_swap_left`, `displays_swap_right`, `displays_swap`).
  `Displays` does not make the four taxa distinct (a gene tree displays `a, a | c, e` whenever
  `{a}` is a cluster), so the results below assume them distinct;
* `displays_trichotomy`: on four distinct leaves, exactly one of the three quartet trees is
  displayed (the gene trees are binary);
* `displays_iff_of_lca`: for leaves `m` below `v.left` and `n` below `v.right`, so that
  `lca(m, n) = v`, the gene tree displays `m, n | z, w` exactly when `z` and `w` are both above
  `v`, or both in one subtree adjacent to the path from `v.left` down to `m`, or both in one
  adjacent to the path from `v.right` down to `n`;
* the bridge to unrooted trees: a gene tree whose leaves are all the taxa, rooted anywhere,
  displays the same quartets as the unrooted tree of its clusters
  (`displays_iff_displays_unroot`), which is binary (`isBinaryTree_unroot_clusters`). So an
  unrooted binary gene tree is represented by any of its rootings, as the paper does ("after
  rooting `T` arbitrarily"), and every unrooted binary tree has one
  (`exists_geneTree_of_isBinaryTree`).
-/

@[expose] public section

namespace Phylogenetics.GeneTree

open Finset

variable {X : Type*} [DecidableEq X] {t : GeneTree X}

/-! ### Symmetries -/

theorem displays_swap_left {a b c e : X} : t.Displays a b c e ↔ t.Displays b a c e := by
  unfold Displays
  rw [Finset.insert_comm a b, Finset.pair_comm a b]

theorem displays_swap_right {a b c e : X} : t.Displays a b c e ↔ t.Displays a b e c := by
  unfold Displays
  rw [Finset.pair_comm c e]

theorem displays_swap {a b c e : X} : t.Displays a b c e ↔ t.Displays c e a b := by
  have h : ({a, b, c, e} : Finset X) = {c, e, a, b} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold Displays
  rw [h]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => or_comm

/-- A displayed quartet is on four leaves of the tree. -/
theorem mem_leaves_of_displays {a b c e : X} (h : t.Displays a b c e) :
    a ∈ t.leaves ∧ b ∈ t.leaves ∧ c ∈ t.leaves ∧ e ∈ t.leaves := by
  obtain ⟨q, hq, hqS, -⟩ := h
  have hS : ({a, b, c, e} : Finset X) ⊆ t.leafSet := by
    rw [← hqS, leafSet_restrict hq]
    exact Finset.inter_subset_left
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_leafSet] using hS

/-! ### Vertices and clusters -/

/-- Every gene tree has a taxon. -/
theorem fdn_leafSet_nonempty (s : GeneTree X) : s.leafSet.Nonempty := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ s.leaves_ne_nil
  exact ⟨x, mem_leafSet.2 hx⟩

/-- The clusters of a gene tree are the sets of the taxa below its vertices. -/
theorem fdn_mem_clusters_iff {C : Finset X} :
    C ∈ t.clusters ↔ ∃ c, t.leafSetAt c = C ∧ C.Nonempty := by
  induction t generalizing C with
  | leaf x =>
    simp only [clusters, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], by rw [leafSetAt_nil, leafSet_leaf], Finset.singleton_nonempty x⟩
    · rintro ⟨c, rfl, hne⟩
      cases c with
      | nil => rw [leafSetAt_nil, leafSet_leaf]
      | cons b c => simp [leafSetAt, subtreeAt] at hne
  | node l r ihl ihr =>
    simp only [clusters, Finset.mem_insert, Finset.mem_union, ihl, ihr]
    constructor
    · rintro (rfl | ⟨c, rfl, hne⟩ | ⟨c, rfl, hne⟩)
      · exact ⟨[], by rw [leafSetAt_nil, leafSet_node],
          (fdn_leafSet_nonempty l).mono Finset.subset_union_left⟩
      · exact ⟨false :: c, fdn_leafSetAt_node_false l r c, hne⟩
      · exact ⟨true :: c, fdn_leafSetAt_node_true l r c, hne⟩
    · rintro ⟨c, rfl, hne⟩
      rcases c with _ | ⟨_ | _, c⟩
      · exact Or.inl (by rw [leafSetAt_nil, leafSet_node])
      · exact Or.inr (Or.inl ⟨c, (fdn_leafSetAt_node_false l r c).symm, hne⟩)
      · exact Or.inr (Or.inr ⟨c, (fdn_leafSetAt_node_true l r c).symm, hne⟩)

/-- Two clusters of a gene tree with distinct leaf labels are nested or disjoint. -/
theorem fdn_clusters_laminar (ht : t.leaves.Nodup) {C D : Finset X} (hC : C ∈ t.clusters)
    (hD : D ∈ t.clusters) : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  obtain ⟨c, rfl, -⟩ := fdn_mem_clusters_iff.1 hC
  obtain ⟨d, rfl, -⟩ := fdn_mem_clusters_iff.1 hD
  by_cases h : Disjoint (t.leafSetAt c) (t.leafSetAt d)
  · exact Or.inr (Or.inr h)
  obtain ⟨x, hxc, hxd⟩ := Finset.not_disjoint_iff.1 h
  rcases List.prefix_or_prefix_of_prefix ((mem_leafSetAt_iff ht).1 hxc).2
      ((mem_leafSetAt_iff ht).1 hxd).2 with h' | h'
  · exact Or.inr (Or.inl (fdn_leafSetAt_subset_of_prefix t h'))
  · exact Or.inl (fdn_leafSetAt_subset_of_prefix t h')

/-- No taxon is below both a vertex under `p ++ [b]` and a vertex under `p ++ [!b]`. -/
theorem fdn_not_mem_both (ht : t.leaves.Nodup) {p w₁ w₂ : List Bool} {b : Bool} {x : X}
    (h₁ : p ++ [b] <+: w₁) (h₂ : p ++ [!b] <+: w₂) (hx₁ : x ∈ t.leafSetAt w₁)
    (hx₂ : x ∈ t.leafSetAt w₂) : False := by
  have e₁ := h₁.trans ((mem_leafSetAt_iff ht).1 hx₁).2
  have e₂ := h₂.trans ((mem_leafSetAt_iff ht).1 hx₂).2
  have := List.prefix_of_prefix_length_le e₁ e₂ (by simp)
  simp at this

omit [DecidableEq X] in
/-- The roots of the subtrees adjacent to the path from `a` down to `M`: the vertices
`p ++ [!y]` for the vertices `p` of the path at or below `a` other than `M`, `y` the next turn. -/
theorem fdn_mem_offPath {a M u : List Bool} :
    u ∈ offPath a M ↔ ∃ p y q, M = p ++ y :: q ∧ a.length ≤ p.length ∧ u = p ++ [!y] := by
  unfold offPath
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hai⟩, rfl⟩
    refine ⟨M.take i, M[i], M.drop (i + 1), ?_, by simp; omega, ?_⟩
    · rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    · simp [offChild, List.getD_eq_getElem?_getD, hi]
  · rintro ⟨p, y, q, rfl, hap, rfl⟩
    refine ⟨p.length, ⟨by simp, hap⟩, ?_⟩
    simp [offChild, List.getD_eq_getElem?_getD]

/-- A vertex `c` under `a`, with leaves below it but not the leaf `m` below `a`, is under the root
of one of the subtrees adjacent to the path from `a` down to `m`. -/
theorem fdn_exists_offPath_prefix (ht : t.leaves.Nodup) {a c : List Bool} {m : X}
    (hm : m ∈ t.leafSetAt a) (hac : a <+: c) (hc : (t.leafSetAt c).Nonempty)
    (hmc : m ∉ t.leafSetAt c) : ∃ u ∈ offPath a (t.addrOf m), u <+: c := by
  obtain ⟨hmt, ham⟩ := (mem_leafSetAt_iff ht).1 hm
  obtain ⟨x, hx⟩ := hc
  obtain ⟨p, hp⟩ : ∃ p, p = commonPrefix c (t.addrOf m) := ⟨_, rfl⟩
  have hpc : p <+: c := hp ▸ fdn_commonPrefix_prefix_left c (t.addrOf m)
  have hpM : p <+: t.addrOf m := hp ▸ fdn_commonPrefix_prefix_right c (t.addrOf m)
  have hmax : ∀ q, q <+: c → q <+: t.addrOf m → q.length ≤ p.length := fun q h₁ h₂ =>
    (hp ▸ fdn_prefix_commonPrefix h₁ h₂).length_le
  have hap : a <+: p := hp ▸ fdn_prefix_commonPrefix hac ham
  obtain ⟨r, hr⟩ := hpc
  obtain ⟨r', hr'⟩ := hpM
  cases r with
  | nil =>
    rw [List.append_nil] at hr
    subst hr
    exact absurd ((mem_leafSetAt_iff ht).2 ⟨hmt, ⟨r', hr'⟩⟩) hmc
  | cons y r =>
    cases r' with
    | nil =>
      rw [List.append_nil] at hr'
      obtain ⟨s, hs, -⟩ := fdn_mem_leafSetAt.1 hx
      rw [← hr, subtreeAt_append, hr', subtreeAt_addrOf hmt] at hs
      simp [subtreeAt] at hs
    | cons y' r' =>
      have hyy : y ≠ y' := by
        rintro rfl
        have := hmax (p ++ [y]) ⟨r, by rw [← hr]; simp⟩ ⟨r', by rw [← hr']; simp⟩
        simp at this
      have hy : y = !y' := by cases y <;> cases y' <;> simp_all
      refine ⟨p ++ [!y'], fdn_mem_offPath.2 ⟨p, y', r', hr'.symm, hap.length_le, rfl⟩, ?_⟩
      rw [← hy, ← hr]
      exact ⟨r, by simp⟩

/-- Some cluster has exactly two of the taxa of a set of at least three taxa of the tree. -/
theorem fdn_exists_cluster_card_inter_eq_two {S : Finset X} (hS : S ⊆ t.leafSet)
    (h3 : 3 ≤ S.card) : ∃ C ∈ t.clusters, (C ∩ S).card = 2 := by
  induction t generalizing S with
  | leaf x =>
    have := Finset.card_le_card hS
    rw [leafSet_leaf, Finset.card_singleton] at this
    omega
  | node l r ihl ihr =>
    have hcover : S ⊆ l.leafSet ∩ S ∪ r.leafSet ∩ S := by
      intro x hx
      have := hS hx
      rw [leafSet_node, Finset.mem_union] at this
      rcases this with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h, hx⟩)
    have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hmem : ∀ C, C ∈ l.clusters ∨ C ∈ r.clusters → C ∈ (node l r).clusters := by
      intro C hC
      simp only [clusters, Finset.mem_insert, Finset.mem_union]
      exact Or.inr hC
    by_cases hl3 : 3 ≤ (l.leafSet ∩ S).card
    · obtain ⟨C, hC, hC2⟩ := ihl Finset.inter_subset_left hl3
      refine ⟨C, hmem C (Or.inl hC), ?_⟩
      rwa [← Finset.inter_assoc, Finset.inter_eq_left.2 (subset_leafSet_of_mem_clusters hC)]
        at hC2
    by_cases hr3 : 3 ≤ (r.leafSet ∩ S).card
    · obtain ⟨C, hC, hC2⟩ := ihr Finset.inter_subset_left hr3
      refine ⟨C, hmem C (Or.inr hC), ?_⟩
      rwa [← Finset.inter_assoc, Finset.inter_eq_left.2 (subset_leafSet_of_mem_clusters hC)]
        at hC2
    by_cases hl2 : (l.leafSet ∩ S).card = 2
    · exact ⟨l.leafSet, hmem _ (Or.inl (leafSet_mem_clusters l)), hl2⟩
    by_cases hr2 : (r.leafSet ∩ S).card = 2
    · exact ⟨r.leafSet, hmem _ (Or.inr (leafSet_mem_clusters r)), hr2⟩
    omega

/-- A set with exactly two of four distinct taxa `a, b, c, e` splits them into two pairs. -/
theorem fdn_split_of_card_inter_eq_two {C : Finset X} {a b c e : X} (hab : a ≠ b) (hac : a ≠ c)
    (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (h : (C ∩ {a, b, c, e}).card = 2) :
    ((a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ e ∉ C) ∨ (c ∈ C ∧ e ∈ C ∧ a ∉ C ∧ b ∉ C)) ∨
      ((a ∈ C ∧ c ∈ C ∧ b ∉ C ∧ e ∉ C) ∨ (b ∈ C ∧ e ∈ C ∧ a ∉ C ∧ c ∉ C)) ∨
      ((a ∈ C ∧ e ∈ C ∧ b ∉ C ∧ c ∉ C) ∨ (b ∈ C ∧ c ∈ C ∧ a ∉ C ∧ e ∉ C)) := by
  have key : C ∩ {a, b, c, e} = ({a, b, c, e} : Finset X).filter (· ∈ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact and_comm
  rw [key] at h
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> by_cases hc : c ∈ C <;> by_cases he : e ∈ C <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hc, he, hab, hac, hae, hbc, hbe,
      hce] at h ⊢

omit [DecidableEq X] in
/-- Two clusters, nested or disjoint, cannot both have a common taxon and each a taxon that the
other lacks. -/
theorem fdn_false_of_laminar {C D : Finset X} (hCD : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) {x y z : X}
    (hxC : x ∈ C) (hxD : x ∈ D) (hyC : y ∈ C) (hyD : y ∉ D) (hzD : z ∈ D) (hzC : z ∉ C) :
    False := by
  rcases hCD with h | h | h
  · exact hyD (h hyC)
  · exact hzC (h hzD)
  · exact Finset.disjoint_left.1 h hxC hxD

/-! ### Exactly one quartet tree on four leaves -/

/-- **A rooted binary gene tree resolves every quartet of its leaves.** On four distinct leaves of a
gene tree with distinct leaf labels, exactly one of the three quartet trees is displayed. -/
theorem displays_trichotomy (ht : t.leaves.Nodup) {a b c e : X} (ha : a ∈ t.leaves)
    (hb : b ∈ t.leaves) (hc : c ∈ t.leaves) (he : e ∈ t.leaves)
    (h4 : ({a, b, c, e} : Finset X).card = 4) :
    (t.Displays a b c e ∨ t.Displays a c b e ∨ t.Displays a e b c) ∧
      ¬ (t.Displays a b c e ∧ t.Displays a c b e) ∧
      ¬ (t.Displays a b c e ∧ t.Displays a e b c) ∧
      ¬ (t.Displays a c b e ∧ t.Displays a e b c) := by
  obtain ⟨hab, hac, hae, hbc, hbe, hce⟩ := ne_of_card_four h4
  have D1 := displays_iff_geneTreeDisplays hab hac hae hbc hbe hce ha hb hc he
  have D2 := displays_iff_geneTreeDisplays hac hab hae hbc.symm hce hbe ha hc hb he
  have D3 := displays_iff_geneTreeDisplays hae hab hac hbe.symm hce.symm hbc ha he hb hc
  simp only [geneTreeDisplays, decide_eq_true_eq] at D1 D2 D3
  rw [D1, D2, D3]
  have lam : ∀ {C D : Finset X}, C ∈ t.clusters → D ∈ t.clusters →
      C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := fun hC hD => fdn_clusters_laminar ht hC hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : ({a, b, c, e} : Finset X) ⊆ t.leafSet := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_leafSet]
      exact ⟨ha, hb, hc, he⟩
    obtain ⟨C, hC, hC2⟩ := fdn_exists_cluster_card_inter_eq_two hS (by rw [h4]; omega)
    have hgoal := fdn_split_of_card_inter_eq_two hab hac hae hbc hbe hce hC2
    rcases hgoal with (h | h) | (h | h) | (h | h)
    · exact Or.inl ⟨C, hC, Or.inl h⟩
    · exact Or.inl ⟨C, hC, Or.inr h⟩
    · exact Or.inr (Or.inl ⟨C, hC, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨C, hC, Or.inr h⟩)
    · exact Or.inr (Or.inr ⟨C, hC, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨C, hC, Or.inr h⟩)
  · rintro ⟨⟨C, hC, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩,
      ⟨D, hD, ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩⟩⟩
    · exact fdn_false_of_laminar (lam hC hD) h1 k1 h2 k3 k2 h3
    · exact fdn_false_of_laminar (lam hC hD) h2 k1 h1 k3 k2 h4
    · exact fdn_false_of_laminar (lam hC hD) h1 k2 h2 k4 k1 h3
    · exact fdn_false_of_laminar (lam hC hD) h2 k2 h1 k4 k1 h4
  · rintro ⟨⟨C, hC, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩,
      ⟨D, hD, ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩⟩⟩
    · exact fdn_false_of_laminar (lam hC hD) h1 k1 h2 k3 k2 h4
    · exact fdn_false_of_laminar (lam hC hD) h2 k1 h1 k3 k2 h3
    · exact fdn_false_of_laminar (lam hC hD) h2 k2 h1 k4 k1 h3
    · exact fdn_false_of_laminar (lam hC hD) h1 k2 h2 k4 k1 h4
  · rintro ⟨⟨C, hC, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩,
      ⟨D, hD, ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩⟩⟩
    · exact fdn_false_of_laminar (lam hC hD) h1 k1 h2 k4 k2 h4
    · exact fdn_false_of_laminar (lam hC hD) h2 k2 h1 k3 k1 h3
    · exact fdn_false_of_laminar (lam hC hD) h2 k2 h1 k3 k1 h3
    · exact fdn_false_of_laminar (lam hC hD) h1 k1 h2 k4 k2 h4

/-! ### The quartets with a given lowest common ancestor of a cherry -/

/-- The subtrees adjacent to the path from `v.left` down to the leaf `m` have their leaves below
`v.left`, disjoint from each other and from `m`. -/
theorem leafSetAt_offPath_subset (ht : t.leaves.Nodup) {a : List Bool} {m : X}
    (hm : m ∈ t.leafSetAt a) {u : List Bool} (hu : u ∈ offPath a (t.addrOf m)) :
    t.leafSetAt u ⊆ t.leafSetAt a ∧ m ∉ t.leafSetAt u := by
  obtain ⟨-, ham⟩ := (mem_leafSetAt_iff ht).1 hm
  obtain ⟨p, y, q, hM, hap, rfl⟩ := fdn_mem_offPath.1 hu
  rw [hM] at ham
  have hap' : a <+: p := List.prefix_of_prefix_length_le ham (List.prefix_append p (y :: q)) hap
  refine ⟨fdn_leafSetAt_subset_of_prefix t (hap'.trans (List.prefix_append p [!y])), fun hmu => ?_⟩
  have := ((mem_leafSetAt_iff ht).1 hmu).2
  rw [hM] at this
  simp at this

theorem disjoint_leafSetAt_offPath (ht : t.leaves.Nodup) {a : List Bool} {m : X}
    {u u' : List Bool} (hu : u ∈ offPath a (t.addrOf m))
    (hu' : u' ∈ offPath a (t.addrOf m)) (huu' : u ≠ u') :
    Disjoint (t.leafSetAt u) (t.leafSetAt u') := by
  obtain ⟨p, y, q, hM, -, rfl⟩ := fdn_mem_offPath.1 hu
  obtain ⟨p', y', q', hM', -, rfl⟩ := fdn_mem_offPath.1 hu'
  rw [Finset.disjoint_left]
  intro x hx hx'
  rcases lt_trichotomy p.length p'.length with hlt | heq | hgt
  · have h1 : p ++ [y] <+: p' := List.prefix_of_prefix_length_le
      (⟨q, by rw [hM]; simp⟩ : p ++ [y] <+: t.addrOf m) ⟨y' :: q', hM'.symm⟩ (by simp; omega)
    exact fdn_not_mem_both ht (b := !y) (List.prefix_refl _)
      (by simpa using h1.trans (List.prefix_append _ _)) hx hx'
  · obtain ⟨rfl, h⟩ := List.append_inj (hM.symm.trans hM') heq
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact huu' rfl
  · have h1 : p' ++ [y'] <+: p := List.prefix_of_prefix_length_le
      (⟨q', by rw [hM']; simp⟩ : p' ++ [y'] <+: t.addrOf m) ⟨y :: q, hM.symm⟩ (by simp; omega)
    exact fdn_not_mem_both ht (b := !y') (List.prefix_refl _)
      (by simpa using h1.trans (List.prefix_append _ _)) hx' hx

/-- The leaves below `a` other than `m` are those of the subtrees adjacent to the path from `a`
down to `m`. -/
theorem leafSetAt_erase_eq_biUnion (ht : t.leaves.Nodup) {a : List Bool} {m : X}
    (hm : m ∈ t.leafSetAt a) :
    (t.leafSetAt a).erase m = (offPath a (t.addrOf m)).biUnion t.leafSetAt := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_biUnion]
  constructor
  · rintro ⟨hxm, hx⟩
    obtain ⟨hxt, hax⟩ := (mem_leafSetAt_iff ht).1 hx
    have hxc : x ∈ t.leafSetAt (t.addrOf x) := (mem_leafSetAt_iff ht).2 ⟨hxt, List.prefix_refl _⟩
    have hmc : m ∉ t.leafSetAt (t.addrOf x) := by
      intro hmc
      simp only [leafSetAt, subtreeAt_addrOf hxt, Option.map_some, Option.getD_some,
        leafSet_leaf, Finset.mem_singleton] at hmc
      exact hxm hmc.symm
    obtain ⟨u, hu, huc⟩ := fdn_exists_offPath_prefix ht hm hax ⟨x, hxc⟩ hmc
    exact ⟨u, hu, fdn_leafSetAt_subset_of_prefix t huc hxc⟩
  · rintro ⟨u, hu, hxu⟩
    obtain ⟨hsub, hmu⟩ := leafSetAt_offPath_subset ht hm hu
    exact ⟨fun h => hmu (h ▸ hxu), hsub hxu⟩

/-- **The quartets `m, n | z, w` with `lca(m, n) = v`.** With `m` below `v.left` and `n` below
`v.right`, the gene tree displays `m, n | z, w` exactly when `z` and `w` are both above `v`, or both
below one root of a subtree adjacent to the path from `v.left` down to `m`, or both below one
adjacent to the path from `v.right` down to `n`. (Supplemental Materials, proofs of Lemmas 4 and 5;
main text, "x, y are siblings if and only if leaves w, z are in the same subtree off the path from
x to y".) -/
theorem displays_iff_of_lca (ht : t.leaves.Nodup) {v : List Bool} {m n z w : X}
    (hm : m ∈ t.leafSetAt (v ++ [false])) (hn : n ∈ t.leafSetAt (v ++ [true]))
    (hz : z ∈ t.leaves) (hw : w ∈ t.leaves) (hzm : z ≠ m) (hzn : z ≠ n) (hwm : w ≠ m)
    (hwn : w ≠ n) (hzw : z ≠ w) :
    t.Displays m n z w ↔
      (z ∈ t.leafSetAbove v ∧ w ∈ t.leafSetAbove v) ∨
        (∃ u ∈ offPath (v ++ [false]) (t.addrOf m), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u) ∨
        (∃ u ∈ offPath (v ++ [true]) (t.addrOf n), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u) := by
  have hmn : m ≠ n := fun h =>
    Finset.disjoint_left.1 (disjoint_leafSetAt_children ht v) hm (h ▸ hn)
  have hmt : m ∈ t.leaves := mem_leafSet.1 (leafSetAt_subset t _ hm)
  have hnt : n ∈ t.leaves := mem_leafSet.1 (leafSetAt_subset t _ hn)
  have hmv : m ∈ t.leafSetAt v := fdn_leafSetAt_subset_of_prefix t (List.prefix_append _ _) hm
  have hnv : n ∈ t.leafSetAt v := fdn_leafSetAt_subset_of_prefix t (List.prefix_append _ _) hn
  have hlca : t.lca m n = v := lca_eq_of_mem ht (b := false) hm hn
  have habove : ∀ {x : X}, x ∈ t.leaves → (x ∈ t.leafSetAbove v ↔ x ∉ t.leafSetAt v) :=
    fun hx => by simp [leafSetAbove, hx]
  rw [displays_iff_geneTreeDisplays hmn hzm.symm hwm.symm hzn.symm hwn.symm hzw hmt hnt hz hw,
    geneTreeDisplays, decide_eq_true_eq, habove hz, habove hw]
  constructor
  · rintro ⟨C, hC, ⟨hmC, hnC, hzC, hwC⟩ | ⟨hzC, hwC, hmC, hnC⟩⟩
    · obtain ⟨c, rfl, -⟩ := fdn_mem_clusters_iff.1 hC
      have hcv : c <+: v := hlca ▸ fdn_prefix_commonPrefix ((mem_leafSetAt_iff ht).1 hmC).2
        ((mem_leafSetAt_iff ht).1 hnC).2
      have hsub := fdn_leafSetAt_subset_of_prefix t hcv
      exact Or.inl ⟨fun h => hzC (hsub h), fun h => hwC (hsub h)⟩
    · obtain ⟨c, rfl, -⟩ := fdn_mem_clusters_iff.1 hC
      by_cases hvc : v <+: c
      · obtain ⟨d, rfl⟩ := hvc
        rcases d with _ | ⟨_ | _, d⟩
        · rw [List.append_nil] at hmC
          exact absurd hmv hmC
        · obtain ⟨u, hu, huc⟩ := fdn_exists_offPath_prefix ht hm ⟨d, by simp⟩ ⟨z, hzC⟩ hmC
          have hsub := fdn_leafSetAt_subset_of_prefix t huc
          exact Or.inr (Or.inl ⟨u, hu, hsub hzC, hsub hwC⟩)
        · obtain ⟨u, hu, huc⟩ := fdn_exists_offPath_prefix ht hn ⟨d, by simp⟩ ⟨z, hzC⟩ hnC
          have hsub := fdn_leafSetAt_subset_of_prefix t huc
          exact Or.inr (Or.inr ⟨u, hu, hsub hzC, hsub hwC⟩)
      · have hout : ∀ {x : X}, x ∈ t.leafSetAt c → x ∉ t.leafSetAt v := by
          intro x hxc hxv
          rcases List.prefix_or_prefix_of_prefix ((mem_leafSetAt_iff ht).1 hxv).2
              ((mem_leafSetAt_iff ht).1 hxc).2 with h | h
          · exact hvc h
          · exact hmC (fdn_leafSetAt_subset_of_prefix t h hmv)
        exact Or.inl ⟨hout hzC, hout hwC⟩
  · rintro (⟨hzv, hwv⟩ | ⟨u, hu, hzu, hwu⟩ | ⟨u, hu, hzu, hwu⟩)
    · exact ⟨t.leafSetAt v, fdn_mem_clusters_iff.2 ⟨v, rfl, ⟨m, hmv⟩⟩,
        Or.inl ⟨hmv, hnv, hzv, hwv⟩⟩
    · obtain ⟨hsub, hmu⟩ := leafSetAt_offPath_subset ht hm hu
      refine ⟨t.leafSetAt u, fdn_mem_clusters_iff.2 ⟨u, rfl, ⟨z, hzu⟩⟩,
        Or.inr ⟨hzu, hwu, hmu, fun hnu => ?_⟩⟩
      exact Finset.disjoint_left.1 (disjoint_leafSetAt_children ht v) (hsub hnu) hn
    · obtain ⟨hsub, hnu⟩ := leafSetAt_offPath_subset ht hn hu
      refine ⟨t.leafSetAt u, fdn_mem_clusters_iff.2 ⟨u, rfl, ⟨z, hzu⟩⟩,
        Or.inr ⟨hzu, hwu, fun hmu => ?_, hnu⟩⟩
      exact Finset.disjoint_left.1 (disjoint_leafSetAt_children ht v) hm (hsub hmu)

/-! ### Unrooted gene trees -/

/-- The clusters of a gene tree whose leaves are all the taxa, each once, form a hierarchy. -/
theorem isHierarchy_clusters [Fintype X] (ht : t.leaves.Nodup) (hu : t.leafSet = univ) :
    IsHierarchy t.clusters := by
  refine ⟨by rw [← hu]; exact leafSet_mem_clusters t, fun x => ?_, fun A hA => ?_,
    fun A hA B hB => fdn_clusters_laminar ht hA hB⟩
  · have hx : x ∈ t.leaves := mem_leafSet.1 (hu ▸ Finset.mem_univ x)
    refine fdn_mem_clusters_iff.2 ⟨t.addrOf x, ?_, Finset.singleton_nonempty x⟩
    simp [leafSetAt, subtreeAt_addrOf hx, leafSet_leaf]
  · obtain ⟨c, rfl, hne⟩ := fdn_mem_clusters_iff.1 hA
    exact hne

/-- The unrooted tree of a gene tree whose leaves are all the taxa, each once, is binary. -/
theorem isBinaryTree_unroot_clusters [Fintype X] (ht : t.leaves.Nodup) (hu : t.leafSet = univ) :
    IsBinaryTree (unroot t.clusters) := by
  refine ⟨t.clusters, isHierarchy_clusters ht hu, rfl,
    (isBinaryHierarchy_iff_card_childClusters.1 ⟨isHierarchy_clusters ht hu, ?_⟩).2⟩
  intro A hA hA2
  obtain ⟨c, rfl, x, hx⟩ := fdn_mem_clusters_iff.1 hA
  obtain ⟨s, hs, -⟩ := fdn_mem_leafSetAt.1 hx
  cases s with
  | leaf y =>
    have : t.leafSetAt c = {y} := by simp [leafSetAt, hs, leafSet_leaf]
    rw [this, Finset.card_singleton] at hA2
    omega
  | node l r =>
    refine ⟨t.leafSetAt (c ++ [false]), ?_, t.leafSetAt (c ++ [true]), ?_,
      disjoint_leafSetAt_children ht c, (leafSetAt_eq_union ⟨l, r, hs⟩).symm⟩
    · refine fdn_mem_clusters_iff.2 ⟨_, rfl, ?_⟩
      rw [leafSetAt_left hs]
      exact fdn_leafSet_nonempty l
    · refine fdn_mem_clusters_iff.2 ⟨_, rfl, ?_⟩
      rw [leafSetAt_right hs]
      exact fdn_leafSet_nonempty r

/-- **Rooting does not change the quartets.** A gene tree whose leaves are all the taxa, each once,
displays `ab|ce` exactly when the unrooted tree of its clusters does. -/
theorem displays_iff_displays_unroot [Fintype X] (hu : t.leafSet = univ)
    {a b c e : X} (h4 : ({a, b, c, e} : Finset X).card = 4) :
    t.Displays a b c e ↔ Phylogenetics.Displays (unroot t.clusters) (quartetTree a b c e h4) := by
  obtain ⟨hab, hac, hae, hbc, hbe, hce⟩ := ne_of_card_four h4
  have hmem : ∀ x, x ∈ t.leaves := fun x => mem_leafSet.1 (hu ▸ Finset.mem_univ x)
  rw [displays_iff_geneTreeDisplays hab hac hae hbc hbe hce (hmem a) (hmem b) (hmem c) (hmem e),
    displays_unroot_quartetTree_iff]

/-- Each cluster `A` of a binary hierarchy is the set of the taxa of a gene tree with distinct leaf
labels whose clusters are the clusters of the hierarchy inside `A`. -/
theorem fdn_exists_geneTree_of_mem_binaryHierarchy [Fintype X] {H : Finset (Finset X)}
    (hH : IsBinaryHierarchy H) : ∀ n, ∀ A ∈ H, A.card = n →
      ∃ s : GeneTree X, s.leaves.Nodup ∧ s.leafSet = A ∧ s.clusters = H.filter (· ⊆ A) := by
  obtain ⟨hHier, hbin⟩ := hH
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hn
  by_cases h2 : 2 ≤ A.card
  · obtain ⟨B, hB, C, hC, hBC, hBCA⟩ := hbin A hA h2
    have hBne := hHier.2.2.1 B hB
    have hCne := hHier.2.2.1 C hC
    have hcard : A.card = B.card + C.card := by
      rw [← hBCA, Finset.card_union_of_disjoint hBC]
    obtain ⟨sB, hBnd, hBset, hBcl⟩ :=
      ih B.card (by have := hCne.card_pos; omega) B hB rfl
    obtain ⟨sC, hCnd, hCset, hCcl⟩ :=
      ih C.card (by have := hBne.card_pos; omega) C hC rfl
    refine ⟨node sB sC, ?_, ?_, ?_⟩
    · simp only [leaves, List.nodup_append]
      refine ⟨hBnd, hCnd, fun x hx y hy hxy => ?_⟩
      subst hxy
      exact Finset.disjoint_left.1 hBC (hBset ▸ mem_leafSet.2 hx) (hCset ▸ mem_leafSet.2 hy)
    · rw [leafSet_node, hBset, hCset, hBCA]
    · rw [clusters, hBset, hCset, hBCA, hBcl, hCcl]
      have hBA : B ⊆ A := hBCA ▸ Finset.subset_union_left
      have hCA : C ⊆ A := hBCA ▸ Finset.subset_union_right
      -- a set inside `A` that misses one of the two children is inside the other
      have hrest : ∀ {D : Finset X}, D ⊆ A → Disjoint D C → D ⊆ B := fun hDA hdis x hx =>
        (Finset.mem_union.1 (hBCA ▸ hDA hx)).resolve_right (Finset.disjoint_left.1 hdis hx)
      have hrest' : ∀ {D : Finset X}, D ⊆ A → Disjoint D B → D ⊆ C := fun hDA hdis x hx =>
        (Finset.mem_union.1 (hBCA ▸ hDA hx)).resolve_left (Finset.disjoint_left.1 hdis hx)
      ext D
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hD, hDB⟩ | ⟨hD, hDC⟩)
        · exact ⟨hA, subset_rfl⟩
        · exact ⟨hD, hDB.trans hBA⟩
        · exact ⟨hD, hDC.trans hCA⟩
      · rintro ⟨hD, hDA⟩
        by_cases hDA' : D = A
        · exact Or.inl hDA'
        right
        rcases hHier.2.2.2 D hD B hB with hDB | hBD | hdis
        · exact Or.inl ⟨hD, hDB⟩
        · rcases hHier.2.2.2 D hD C hC with hDC | hCD | hdis'
          · obtain ⟨b, hb⟩ := hBne
            exact absurd (hDC (hBD hb)) (Finset.disjoint_left.1 hBC hb)
          · exact absurd (Finset.Subset.antisymm hDA (hBCA ▸ Finset.union_subset hBD hCD)) hDA'
          · exact Or.inl ⟨hD, hrest hDA hdis'⟩
        · exact Or.inr ⟨hD, hrest' hDA hdis⟩
  · obtain ⟨x, rfl⟩ : ∃ x, A = {x} := Finset.card_eq_one.1 (by
      have := (hHier.2.2.1 A hA).card_pos
      omega)
    refine ⟨leaf x, by simp [leaves], leafSet_leaf x, ?_⟩
    ext D
    simp only [clusters, Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro rfl
      exact ⟨hA, subset_rfl⟩
    · rintro ⟨hD, hDx⟩
      rcases Finset.subset_singleton_iff.1 hDx with rfl | rfl
      · exact absurd (hHier.2.2.1 _ hD) Finset.not_nonempty_empty
      · rfl

/-- **Every unrooted binary tree is the unrooted tree of a gene tree.** So the statements about gene
trees with all the taxa, each once, cover every unrooted binary gene tree, given by any of its
rootings. -/
theorem exists_geneTree_of_isBinaryTree [Fintype X] {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    ∃ t : GeneTree X, t.leaves.Nodup ∧ t.leafSet = univ ∧ unroot t.clusters = T := by
  obtain ⟨H, hH, hHT, hbin⟩ := hT
  obtain ⟨s, hnd, hset, hcl⟩ := fdn_exists_geneTree_of_mem_binaryHierarchy
    (isBinaryHierarchy_iff_card_childClusters.2 ⟨hH, hbin⟩) _ univ hH.1 rfl
  refine ⟨s, hnd, hset, ?_⟩
  rw [hcl, Finset.filter_true_of_mem fun D _ => Finset.subset_univ D, hHT]

end Phylogenetics.GeneTree
