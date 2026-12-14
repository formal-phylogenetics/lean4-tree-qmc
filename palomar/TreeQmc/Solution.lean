module

public import TreeQmc.Bridge
public import TreeQmc.Importance
public import TreeQmc.Examples.Figure6

/-! # TREE-QMC (Han, Molloy 2023): the proofs of the statements of record

Restates each theorem of `TreeQmc.Challenge` word for word, in the namespace `TreeQmcChallenge`, and
proves it from the library, through the bridges of `TreeQmc.Bridge` between the Challenge's
definitions on gene trees and the library's. It is the entry point of the library. -/

public section

namespace TreeQmcChallenge

open Finset TreeQmc

/-- **Lemma 1.** The total weight of the pairs of species of `s` with distinct labels is `g₀`. -/
theorem lemma1 {S L : Type*} [DecidableEq S] [DecidableEq L] {ℓ : Labelling S L}
    (hℓ : ℓ.IsValid) (s : Finset S) : pairWeight ℓ ∅ s = g0 ℓ s :=
  TreeQmc.lemma1 hℓ s

/-- **The quartet graph from the gene trees**, bad edges. -/
theorem badEdge_quartetWeight {S L : Type*} [DecidableEq S] [DecidableEq L] [Fintype L]
    (ℓ : Labelling S L) {k : ℕ} (ts : Fin k → Model.GeneTree S) (hts : ∀ i, (ts i).leaves.Nodup)
    {X Y : L} (hXY : X ≠ Y) :
    Model.badEdge (Model.quartetWeight ℓ ts) X Y = ∑ i, Model.bad ℓ (ts i) X Y := by
  have h := TreeQmc.badEdge_quartetWeight ℓ (fun i => (ts i).toGeneTree)
    (fun i => by simpa using hts i) hXY
  rw [← Model.badEdge_eq] at h
  simp only [Model.bad_eq]
  rw [← h]
  congr 1
  funext q
  exact Model.quartetWeight_eq ℓ ts q

/-- **The quartet graph from the gene trees**, good edges. -/
theorem goodEdge_quartetWeight {S L : Type*} [DecidableEq S] [DecidableEq L] [Fintype L]
    (ℓ : Labelling S L) {k : ℕ} (ts : Fin k → Model.GeneTree S) (hts : ∀ i, (ts i).leaves.Nodup)
    {X Y : L} (hXY : X ≠ Y) :
    Model.goodEdge (Model.quartetWeight ℓ ts) X Y = ∑ i, Model.good ℓ (ts i) X Y := by
  have h := TreeQmc.goodEdge_quartetWeight ℓ (fun i => (ts i).toGeneTree)
    (fun i => by simpa using hts i) hXY
  rw [← Model.goodEdge_eq] at h
  simp only [Model.good_eq]
  rw [← h]
  congr 1
  funext q
  exact Model.quartetWeight_eq ℓ ts q

/-- **Normalization**: each gene tree casts one vote, split over the three quartet trees, on each set
of four labels. -/
theorem one_vote {S L : Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    (ℓ : Labelling S L) {k : ℕ} (ts : Fin k → Model.GeneTree S)
    (hts : ∀ i, (ts i).leaves.Nodup ∧ (ts i).leafSet = univ) {q : Finset L} (hq : q.card = 4)
    (hnorm : ∀ D ∈ q, ∑ m with ℓ.label m = D, ℓ.imp m = 1) :
    ∑ r ∈ univ.filter (fun r : Model.QuartetTree L => r.taxa = q), Model.quartetWeight ℓ ts r = k := by
  rw [Model.sum_treesOn_quartetWeight]
  exact TreeQmc.quartetWeight_treesOn ℓ _ (fun i => by simpa using hts i) hq hnorm

/-- **Eqs. 6-10.** For a singly labeled gene tree rooted anywhere, with `x` below the left child of
`lca(x, y)`: `B[X, Y] = C(n - c[lca(x, y)], 2) + (p[x] - p[lca(x, y).left]) +
(p[y] - p[lca(x, y).right])`. -/
theorem equation6 {S : Type*} [DecidableEq S] {t : Model.GeneTree S} (ht : t.leaves.Nodup) {x y : S}
    (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) (hxy : x ≠ y)
    (hleft : x ∈ t.leafSetAt (t.lca x y ++ [false])) :
    Model.bad (Labelling.trivial S) t x y =
      ((t.leafSet.card - Model.leafCount t (t.lca x y)).choose 2 : ℝ) +
        (Model.prefixCount t (t.addrOf x) - Model.prefixCount t (t.lca x y ++ [false])) +
        (Model.prefixCount t (t.addrOf y) - Model.prefixCount t (t.lca x y ++ [true])) := by
  have h := TreeQmc.equation6 (t := t.toGeneTree) (by simpa using ht) (by simpa using hx)
    (by simpa using hy) hxy (by simpa using hleft)
  simp only [Model.bad_eq, Model.leafCount_eq, Model.prefixCount_eq]
  simpa using h

/-- **Theorem 4.** Algorithm 2 computes `B[X, Y]`. -/
theorem theorem4 {S L : Type*} [DecidableEq S] [DecidableEq L] {ℓ : Labelling S L}
    (hℓ : ℓ.IsValid) {t : Model.GeneTree S} (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    Model.algorithm2 ℓ t X Y = Model.bad ℓ t X Y := by
  rw [Model.algorithm2_eq, Model.bad_eq]
  exact TreeQmc.theorem4 hℓ (by simpa using ht) hXY

/-- **Theorem 5.** Algorithm 3 computes `G[X, Y]` from the `B` of Algorithm 2. -/
theorem theorem5 {S L : Type*} [DecidableEq S] [DecidableEq L] {ℓ : Labelling S L}
    (hℓ : ℓ.IsValid) {t : Model.GeneTree S} (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y)
    (hXs : ℓ.isArt X = false → ∃ x ∈ t.leafSet, ℓ.label x = X)
    (hYs : ℓ.isArt Y = false → ∃ y ∈ t.leafSet, ℓ.label y = Y) :
    Model.algorithm3 ℓ t (Model.algorithm2 ℓ t) X Y = Model.good ℓ t X Y := by
  have hB : Model.algorithm2 ℓ t = TreeQmc.algorithm2 ℓ t.toGeneTree := by
    funext X' Y'
    exact Model.algorithm2_eq ℓ t X' Y'
  rw [Model.algorithm3_eq, hB, Model.good_eq]
  exact TreeQmc.theorem5 hℓ (by simpa using ht) hXY (by simpa using hXs) (by simpa using hYs)

/-- **Eq. 5.** The importance values of the leaves of `T_Z` sum to 1. -/
theorem sum_importance {S : Type*} [DecidableEq S] {T : RTree S} (hT : T.WellFormed)
    (hnd : T.leaves.Nodup) : (T.leaves.map T.importance).sum = 1 :=
  TreeQmc.RTree.sum_importance hT hnd

/-- **Eq. 5**, the example: `I(6) = I(7) = 1/3`, `I(0) = I(9) = 1/6` on `(6, 7, (0, 9)X)Z`. -/
theorem eq5_example :
    exampleTZ.importance 6 = 1 / 3 ∧ exampleTZ.importance 7 = 1 / 3 ∧
      exampleTZ.importance 0 = 1 / 6 ∧ exampleTZ.importance 9 = 1 / 6 :=
  TreeQmc.main_eq5_example

/-- **Theorem 1.** `B` and `G` cost `O(s² n)` per gene tree. -/
theorem theorem1 : ∃ C : ℕ, ∀ {S L : Type} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)
    (Λ : Finset L) (t : Model.GeneTree S), ℓ.IsValid → t.leaves.Nodup →
    (∀ m ∈ t.leaves, ℓ.label m ∈ Λ) → Model.graphCost ℓ Λ t ≤ C * Λ.card ^ 2 * t.leaves.length := by
  obtain ⟨C, hC⟩ := TreeQmc.theorem1
  refine ⟨C, fun ℓ Λ t hℓ ht hΛ => ?_⟩
  rw [Model.graphCost_eq]
  simpa using hC ℓ Λ t.toGeneTree hℓ (by simpa using ht) (by simpa using hΛ)

/-- **Theorem 2.** Seeking the cut costs `O(s²)`. -/
theorem theorem2 : ∃ C : ℕ, ∀ s, 1 ≤ s → cutCost s ≤ C * s ^ 2 :=
  TreeQmc.theorem2

/-- **Theorem 3.** A perfectly balanced run costs `O(n³ k)`. -/
theorem theorem3 : ∃ C : ℕ, ∀ (p k : ℕ) {S L : Type} [Fintype S] [DecidableEq S] [DecidableEq L]
    (ts : Fin k → Model.GeneTree S) (ℓ : ℕ → ℕ → Labelling S L) (Λ : ℕ → ℕ → Finset L),
    Fintype.card S = 2 ^ p + 2 → 1 ≤ k →
    (∀ q, (ts q).leaves.Nodup ∧ (ts q).leafSet = univ) →
    (∀ i ≤ p, ∀ j < 2 ^ i, (ℓ i j).IsValid ∧ (Λ i j).card = 2 ^ (p - i) + 2 ∧
      ∀ m, (ℓ i j).label m ∈ Λ i j) →
    ∑ i ∈ range (p + 1), ∑ j ∈ range (2 ^ i),
      (∑ q, Model.graphCost (ℓ i j) (Λ i j) (ts q) + cutCost (Λ i j).card) ≤
        C * (2 ^ p + 2) ^ 3 * k := by
  obtain ⟨C, hC⟩ := TreeQmc.theorem3
  refine ⟨C, fun p k S L _ _ _ ts ℓ Λ hS hk hts hΛ => ?_⟩
  simp only [Model.graphCost_eq]
  exact hC p k (fun q => (ts q).toGeneTree) ℓ Λ hS hk (fun q => by simpa using hts q) hΛ

/-- **Fig. 6.** `B[0, 17] = 16` on the tree of the figure. -/
theorem fig6_bad : Model.bad (Labelling.trivial (Fin 18)) Model.fig6Tree 0 17 = 16 := by
  rw [Model.bad_eq]
  exact (TreeQmc.fig6_bad).2

end TreeQmcChallenge
