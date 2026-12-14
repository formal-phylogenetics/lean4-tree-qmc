module

public import TreeQmc.Algorithms

/-!
# The cost of building the quartet graph (Theorem 1)

Han, Molloy 2023, Methods, "TREE-QMC: efficient quartet graph construction" and "Computing the bad
edges ..."; Supplemental Materials, Sections 5.2, 5.3 and 5.5, Theorem 1.

The cost model is the paper's: an entry of a table, or an iteration of the loop of Algorithm 2
(lines 4-23) or of Algorithm 3, is one operation; so is each `c_D[v]` read to form `G₁[v]` and
`G₂[v]`.

* `preprocessingCost`: the tables of the preprocessing phase, per vertex: `c₀`, `g₀`, `p₀` (one
  entry each); `c_Y`, `g_Y`, `p_X`, `f_{Y,0}` (`b` entries each); `G₁`, `G₂` (`b` reads each);
  `g_{X,Y}`, `f_{Y,X}` (`b²` entries each).
* `alg2Iterations`: the triples `(v, X, Y)` of Algorithm 2, split into `triplesSS` (two
  singletons), `triplesSA` (a singleton and an artificial taxon) and `triplesAA` (two artificial
  taxa); `triplesSS_le`: "there is only one unique `v` ... the lowest common ancestor", `≤ a²`;
  `triplesSA_le`: "`v` must be one of the ancestors of `X`", `≤ 2abh`; `triplesAA_le`: `≤ b² n`.
* `alg3Iterations`: one entry of `G` per pair of taxa, `s²`.
* `theorem1`: **Theorem 1**, `O(s² n)` per gene tree; `theorem1_trees`: `O(s² n k)` for `k` gene
  trees. `main_case_costs` (Methods, the three cases) and `main_singly_cost` (`O(n²)` for a singly
  labeled gene tree).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L) (Λ : Finset L)

/-- `a`: the number of singletons among the labels `Λ` of the subproblem. -/
def numSingletons : ℕ := (Λ.filter fun D => ℓ.isArt D = false).card

/-- The preprocessing phase of Theorem 1's proof, counted in table entries over the vertices of
`t`: `c₀`, `g₀`, `p₀` (one each); `c_Y`, `g_Y`, `p_X`, `f_{Y,0}` (`b` each); `G₁`, `G₂` (`b` reads
each); `g_{X,Y}`, `f_{Y,X}` (`b²` each). -/
def preprocessingCost (t : GeneTree S) : ℕ :=
  (t.internalVertices.card + t.leaves.length) *
    (3 + 6 * numArtificial ℓ Λ + 2 * numArtificial ℓ Λ ^ 2)

/-- The iterations of Algorithm 2 (lines 4-23), each of constant cost: the triples `(v, X, Y)` with
`v` internal, `X` below `v.left`, `Y ≠ X` below `v.right`. -/
def alg2Iterations (t : GeneTree S) : ℕ :=
  ∑ v ∈ t.internalVertices,
    ((labelsAt ℓ t (v ++ [false]) ×ˢ labelsAt ℓ t (v ++ [true])).filter fun p => p.1 ≠ p.2).card

/-- The triples of Algorithm 2 with the kinds `kX`, `kY` of `X` and `Y` (`true`: artificial). -/
def triplesOfKind (t : GeneTree S) (kX kY : Bool) : ℕ :=
  ∑ v ∈ t.internalVertices,
    ((labelsAt ℓ t (v ++ [false]) ×ˢ labelsAt ℓ t (v ++ [true])).filter fun p =>
      p.1 ≠ p.2 ∧ ℓ.isArt p.1 = kX ∧ ℓ.isArt p.2 = kY).card

/-- The triples with two singletons. -/
def triplesSS (t : GeneTree S) : ℕ := triplesOfKind ℓ t false false

/-- The triples with a singleton and an artificial taxon, in either order. -/
def triplesSA (t : GeneTree S) : ℕ := triplesOfKind ℓ t false true + triplesOfKind ℓ t true false

/-- The triples with two artificial taxa. -/
def triplesAA (t : GeneTree S) : ℕ := triplesOfKind ℓ t true true

/-- The cost of computing `B` and `G` for one gene tree with Algorithms 1-3. -/
def graphCost (t : GeneTree S) : ℕ :=
  preprocessingCost ℓ Λ t + alg2Iterations ℓ t + alg3Iterations Λ

variable {ℓ Λ} {t : GeneTree S}

/-- The labels below a vertex are those of the leaves below it. -/
private theorem gc_mem_labelsAt {v : List Bool} {X : L} :
    X ∈ labelsAt ℓ t v ↔ ∃ x ∈ t.leafSetAt v, ℓ.label x = X :=
  Finset.mem_image

/-- A label below a vertex is a label of the subproblem. -/
private theorem gc_mem_of_mem_labelsAt (hΛ : ∀ m ∈ t.leaves, ℓ.label m ∈ Λ) {v : List Bool}
    {X : L} (hX : X ∈ labelsAt ℓ t v) : X ∈ Λ := by
  obtain ⟨x, hx, rfl⟩ := gc_mem_labelsAt.1 hX
  exact hΛ x (mem_leafSet.1 (leafSetAt_subset t v hx))

/-- A vertex with a label below one of its children is on the path from the root to a leaf, above
it: its depth is less than the height. -/
private theorem gc_length_lt_height (ht : t.leaves.Nodup) {v : List Bool} {c : Bool} {X : L}
    (hX : X ∈ labelsAt ℓ t (v ++ [c])) : v.length < t.height := by
  obtain ⟨x, hx, -⟩ := gc_mem_labelsAt.1 hX
  obtain ⟨-, hp⟩ := (mem_leafSetAt_iff ht).1 hx
  have h1 := hp.length_le
  have h2 : (t.addrOf x).length ≤ t.height := length_addrOf_le
  simp only [List.length_append, List.length_singleton] at h1
  omega

omit [DecidableEq S] [DecidableEq L] in
/-- A singleton labels one leaf: two leaves with the same singleton label are the same. -/
private theorem gc_eq_of_label_eq (hℓ : ℓ.IsValid) {x x' : S} {X : L} (hXs : ℓ.isArt X = false)
    (hx : ℓ.label x = X) (hx' : ℓ.label x' = X) : x = x' :=
  hℓ.eq_of_label_eq x x' (hx ▸ hXs) (hx.trans hx'.symm)

/-- The vertices with a singleton `X` below one of their children are ancestors of the leaf
labelled `X`, one at each depth: such a vertex is determined by its depth. -/
private theorem gc_eq_of_singleton (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {v v' : List Bool}
    {c c' : Bool} {X : L} (hXs : ℓ.isArt X = false) (hX : X ∈ labelsAt ℓ t (v ++ [c]))
    (hX' : X ∈ labelsAt ℓ t (v' ++ [c'])) (hlen : v.length = v'.length) : v = v' := by
  obtain ⟨x, hx, hxX⟩ := gc_mem_labelsAt.1 hX
  obtain ⟨x', hx', hxX'⟩ := gc_mem_labelsAt.1 hX'
  obtain rfl := gc_eq_of_label_eq hℓ hXs hxX hxX'
  obtain ⟨-, hp⟩ := (mem_leafSetAt_iff ht).1 hx
  obtain ⟨-, hp'⟩ := (mem_leafSetAt_iff ht).1 hx'
  have hv : v <+: t.addrOf x := (List.prefix_append v [c]).trans hp
  have hv' : v' <+: t.addrOf x := (List.prefix_append v' [c']).trans hp'
  exact (List.prefix_of_prefix_length_le hv hv' hlen.le).eq_of_length hlen

/-- Counting the pairs `(i, a)` with `a ∈ F i` by an injection into `T`. -/
private theorem gc_sum_card_le {ι α β : Type*} {I : Finset ι} {F : ι → Finset α} {T : Finset β}
    (f : ι → α → β) (hmaps : ∀ i ∈ I, ∀ a ∈ F i, f i a ∈ T)
    (hinj : ∀ i ∈ I, ∀ a ∈ F i, ∀ j ∈ I, ∀ b ∈ F j, f i a = f j b → i = j ∧ a = b) :
    ∑ i ∈ I, (F i).card ≤ T.card := by
  rw [← Finset.card_sigma I F]
  refine Finset.card_le_card_of_injOn (fun p => f p.1 p.2) ?_ ?_
  · rintro ⟨i, a⟩ h
    rw [Finset.mem_coe, Finset.mem_sigma] at h
    exact Finset.mem_coe.2 (hmaps i h.1 a h.2)
  · rintro ⟨i, a⟩ h ⟨j, b⟩ h' e
    rw [Finset.mem_coe, Finset.mem_sigma] at h h'
    obtain ⟨rfl, rfl⟩ := hinj i h.1 a h.2 j h'.1 b h'.2 e
    rfl

/-- `supp:thm1`, the proof: the iterations of Algorithm 2 are those of the three kinds. -/
theorem alg2Iterations_eq (t : GeneTree S) :
    alg2Iterations ℓ t = triplesSS ℓ t + triplesSA ℓ t + triplesAA ℓ t := by
  simp only [alg2Iterations, triplesSS, triplesSA, triplesAA, triplesOfKind, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
  cases ℓ.isArt p.1 <;> cases ℓ.isArt p.2 <;> simp

/-- `supp:thm1`, the proof: "If both `X` and `Y` are singletons, then there is only one unique `v`
at which `B[X, Y]` or `B[Y, X]` are updated because `v` must be the LCA of `X` and `Y`. As a result,
... the number of triplets for all singleton pairs of `X` and `Y` is `O(a²)`." -/
theorem triplesSS_le (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup)
    (hΛ : ∀ m ∈ t.leaves, ℓ.label m ∈ Λ) : triplesSS ℓ t ≤ numSingletons ℓ Λ ^ 2 := by
  rw [triplesSS, triplesOfKind, numSingletons, sq, ← Finset.card_product]
  refine gc_sum_card_le (fun _ p => p) ?_ ?_
  · intro v _ p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨gc_mem_of_mem_labelsAt hΛ hp.1.1, hp.2.2.1⟩,
      gc_mem_of_mem_labelsAt hΛ hp.1.2, hp.2.2.2⟩
  · intro v _ p hp v' _ p' hp' e
    obtain rfl : p = p' := e
    refine ⟨?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hp hp'
    obtain ⟨x, hx, hxX⟩ := gc_mem_labelsAt.1 hp.1.1
    obtain ⟨y, hy, hyY⟩ := gc_mem_labelsAt.1 hp.1.2
    obtain ⟨x', hx', hxX'⟩ := gc_mem_labelsAt.1 hp'.1.1
    obtain ⟨y', hy', hyY'⟩ := gc_mem_labelsAt.1 hp'.1.2
    obtain rfl := gc_eq_of_label_eq hℓ hp.2.2.1 hxX hxX'
    obtain rfl := gc_eq_of_label_eq hℓ hp.2.2.2 hyY hyY'
    rw [← lca_eq_of_mem ht (b := false) hx hy, ← lca_eq_of_mem ht (b := false) hx' hy']

/-- `supp:thm1`, the proof: "If `X` is a singleton and `Y` is an artificial taxon, the number of `v`
is `O(h)`, where `h` is the height of `T`, because `v` must be one of the ancestors of `X`. In this
case, the number of the triplets is `O(abh)`. The same holds in the case where `Y` is a singleton
and `X` is an artificial taxa." -/
theorem triplesSA_le (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup)
    (hΛ : ∀ m ∈ t.leaves, ℓ.label m ∈ Λ) :
    triplesSA ℓ t ≤ 2 * numSingletons ℓ Λ * numArtificial ℓ Λ * t.height := by
  have hFT : triplesOfKind ℓ t false true ≤
      numSingletons ℓ Λ * numArtificial ℓ Λ * t.height := by
    rw [triplesOfKind, numSingletons, numArtificial, mul_assoc, ← Finset.card_range t.height,
      ← Finset.card_product, ← Finset.card_product]
    refine gc_sum_card_le (fun v p => (p.1, p.2, v.length)) ?_ ?_
    · intro v _ p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨gc_mem_of_mem_labelsAt hΛ hp.1.1, hp.2.2.1⟩,
        ⟨gc_mem_of_mem_labelsAt hΛ hp.1.2, hp.2.2.2⟩, gc_length_lt_height ht hp.1.1⟩
    · rintro v _ ⟨X, Y⟩ hp v' _ ⟨X', Y'⟩ hp' e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, hlen⟩ := e
      simp only [Finset.mem_filter, Finset.mem_product] at hp hp'
      exact ⟨gc_eq_of_singleton hℓ ht hp.2.2.1 hp.1.1 hp'.1.1 hlen, rfl⟩
  have hTF : triplesOfKind ℓ t true false ≤
      numSingletons ℓ Λ * numArtificial ℓ Λ * t.height := by
    rw [triplesOfKind, numSingletons, numArtificial, mul_assoc, ← Finset.card_range t.height,
      ← Finset.card_product, ← Finset.card_product]
    refine gc_sum_card_le (fun v p => (p.2, p.1, v.length)) ?_ ?_
    · intro v _ p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨gc_mem_of_mem_labelsAt hΛ hp.1.2, hp.2.2.2⟩,
        ⟨gc_mem_of_mem_labelsAt hΛ hp.1.1, hp.2.2.1⟩, gc_length_lt_height ht hp.1.2⟩
    · rintro v _ ⟨X, Y⟩ hp v' _ ⟨X', Y'⟩ hp' e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, hlen⟩ := e
      simp only [Finset.mem_filter, Finset.mem_product] at hp hp'
      exact ⟨gc_eq_of_singleton hℓ ht hp.2.2.2 hp.1.2 hp'.1.2 hlen, rfl⟩
  calc triplesSA ℓ t = triplesOfKind ℓ t false true + triplesOfKind ℓ t true false := rfl
    _ ≤ numSingletons ℓ Λ * numArtificial ℓ Λ * t.height +
        numSingletons ℓ Λ * numArtificial ℓ Λ * t.height := add_le_add hFT hTF
    _ = 2 * numSingletons ℓ Λ * numArtificial ℓ Λ * t.height := by ring

/-- `supp:thm1`, the proof: "If both `X` and `Y` are artificial taxa, then the number of `v` is
`O(n)` since `v` could be any inner node in the tree, and hence the number of triplets is
`O(b² n)`." -/
theorem triplesAA_le (hΛ : ∀ m ∈ t.leaves, ℓ.label m ∈ Λ) :
    triplesAA ℓ t ≤ numArtificial ℓ Λ ^ 2 * t.leaves.length := by
  have hI := card_internalVertices t
  calc triplesAA ℓ t ≤ ∑ _v ∈ t.internalVertices, numArtificial ℓ Λ ^ 2 := by
        unfold triplesAA triplesOfKind
        refine Finset.sum_le_sum fun v _ => ?_
        rw [numArtificial, sq, ← Finset.card_product]
        refine Finset.card_le_card fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨gc_mem_of_mem_labelsAt hΛ hp.1.1, hp.2.2.1⟩,
          gc_mem_of_mem_labelsAt hΛ hp.1.2, hp.2.2.2⟩
    _ = numArtificial ℓ Λ ^ 2 * t.internalVertices.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ numArtificial ℓ Λ ^ 2 * t.leaves.length := by
        gcongr
        omega

/-- **Theorem 1** (`supp:thm1`): "Let `n` leaves in the gene tree `T`, and let `s` be the number of
leaf labels for the current subproblem. Then, we compute `B` and `G` in `O(s² n)` time using
Algorithms 1-3." The proof's `O(a² + abh + b² n) = O(s² n)` uses `h < n`
(`GeneTree.height_lt_length_leaves`). -/
theorem theorem1 : ∃ C : ℕ, ∀ {S L : Type} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)
    (Λ : Finset L) (t : GeneTree S), ℓ.IsValid → t.leaves.Nodup →
    (∀ m ∈ t.leaves, ℓ.label m ∈ Λ) → graphCost ℓ Λ t ≤ C * Λ.card ^ 2 * t.leaves.length := by
  refine ⟨27, fun {S L} _ _ ℓ Λ t hℓ ht hΛ => ?_⟩
  have hSS := triplesSS_le hℓ ht hΛ
  have hSA := triplesSA_le hℓ ht hΛ
  have hAA := triplesAA_le hΛ
  have hI := card_internalVertices t
  have hh := height_lt_length_leaves t
  have hn := one_le_length_leaves t
  have ha : numSingletons ℓ Λ ≤ Λ.card := Finset.card_filter_le _ _
  have hb : numArtificial ℓ Λ ≤ Λ.card := Finset.card_filter_le _ _
  have hs : 1 ≤ Λ.card := by
    obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hn
    exact Finset.card_pos.2 ⟨_, hΛ m hm⟩
  rw [graphCost, preprocessingCost, alg2Iterations_eq, alg3Iterations]
  set a := numSingletons ℓ Λ
  set b := numArtificial ℓ Λ
  set s := Λ.card
  set n := t.leaves.length
  have hP : 3 + 6 * b + 2 * b ^ 2 ≤ 11 * s ^ 2 := by
    have h1 : b ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hb 2
    have h2 : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
    have h3 : s ≤ s ^ 2 := by nlinarith
    omega
  have e1 : (t.internalVertices.card + n) * (3 + 6 * b + 2 * b ^ 2) ≤ (2 * n) * (11 * s ^ 2) := by
    gcongr
    omega
  have e2 : a ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left ha 2
  have e3 : 2 * a * b * t.height ≤ 2 * s * s * n := by gcongr
  have e4 : s ^ 2 ≤ s ^ 2 * n := Nat.le_mul_of_pos_right _ hn
  have e5 : b ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hb 2
  nlinarith

/-- **Theorem 1**, for `k` gene trees (`supp:thm1`; `main:complexity-cases`): "for a subproblem with
`s = a + b` taxa, the quartet graph can be constructed in `O(s² n k)` time by applying this
algorithm to all gene trees". -/
theorem theorem1_trees : ∃ C : ℕ, ∀ {S L : Type} [DecidableEq S] [DecidableEq L]
    (ℓ : Labelling S L) (Λ : Finset L) {k n : ℕ} (ts : Fin k → GeneTree S), ℓ.IsValid →
    (∀ i, (ts i).leaves.Nodup ∧ (ts i).leaves.length = n ∧ ∀ m ∈ (ts i).leaves, ℓ.label m ∈ Λ) →
    ∑ i, graphCost ℓ Λ (ts i) ≤ C * Λ.card ^ 2 * n * k := by
  obtain ⟨C, hC⟩ := theorem1
  refine ⟨C, fun {S L} _ _ ℓ Λ k n ts hℓ hts => ?_⟩
  calc ∑ i, graphCost ℓ Λ (ts i) ≤ ∑ _i : Fin k, C * Λ.card ^ 2 * n := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← (hts i).2.1]
        exact hC ℓ Λ (ts i) hℓ (hts i).1 (hts i).2.2
    _ = C * Λ.card ^ 2 * n * k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- `main:complexity-cases` and the supplement's Sections 5.1-5.3: "For one gene tree, `G[X, Y]` and
`B[X, Y]` can be computed for all pairs `X, Y` in case 1, case 2, and case 3 in `O(a²)` time,
`O(abn)` and `O(b² n)` time, respectively" (with the preprocessing, `O(a² + bn)`, `O(abh + bn)` and
`O(b² n)`): the iterations of each case, and the preprocessing, `O((1 + b + b²) n)`. -/
theorem main_case_costs (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup)
    (hΛ : ∀ m ∈ t.leaves, ℓ.label m ∈ Λ) :
    triplesSS ℓ t ≤ numSingletons ℓ Λ ^ 2 ∧
      triplesSA ℓ t ≤ 2 * numSingletons ℓ Λ * numArtificial ℓ Λ * t.leaves.length ∧
      triplesAA ℓ t ≤ numArtificial ℓ Λ ^ 2 * t.leaves.length ∧
      preprocessingCost ℓ Λ t ≤
        2 * (3 + 6 * numArtificial ℓ Λ + 2 * numArtificial ℓ Λ ^ 2) * t.leaves.length := by
  have hI := card_internalVertices t
  have hh := height_lt_length_leaves t
  refine ⟨triplesSS_le hℓ ht hΛ, (triplesSA_le hℓ ht hΛ).trans ?_, triplesAA_le hΛ, ?_⟩
  · gcongr
  · rw [preprocessingCost]
    calc (t.internalVertices.card + t.leaves.length) *
          (3 + 6 * numArtificial ℓ Λ + 2 * numArtificial ℓ Λ ^ 2) ≤
        (2 * t.leaves.length) * (3 + 6 * numArtificial ℓ Λ + 2 * numArtificial ℓ Λ ^ 2) := by
          gcongr
          omega
      _ = _ := by ring

/-- `main:singly-n2`: "Thus, we can compute `B` in `O(n²)` time, provided that `T` is singly
labeled." -/
theorem main_singly_cost : ∃ C : ℕ, ∀ {S : Type} [DecidableEq S] (t : GeneTree S),
    t.leaves.Nodup →
    preprocessingCost (Labelling.trivial S) t.leafSet t + alg2Iterations (Labelling.trivial S) t ≤
      C * t.leaves.length ^ 2 := by
  refine ⟨7, fun {S} _ t ht => ?_⟩
  have hℓ : (Labelling.trivial S).IsValid := Labelling.isValid_trivial
  have hΛ : ∀ m ∈ t.leaves, (Labelling.trivial S).label m ∈ t.leafSet :=
    fun m hm => mem_leafSet.2 hm
  have hb : numArtificial (Labelling.trivial S) t.leafSet = 0 := by
    simp [numArtificial, Labelling.trivial]
  have ha : numSingletons (Labelling.trivial S) t.leafSet ≤ t.leaves.length :=
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
  have hSS := triplesSS_le hℓ ht hΛ
  have hSA := triplesSA_le hℓ ht hΛ
  have hAA := triplesAA_le hΛ
  rw [hb] at hSA hAA
  rw [preprocessingCost, hb, alg2Iterations_eq]
  have hI := card_internalVertices t
  have hn := one_le_length_leaves t
  have e2 := Nat.pow_le_pow_left ha 2
  simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    nonpos_iff_eq_zero, add_zero] at hSA hAA ⊢
  nlinarith

end TreeQmc
