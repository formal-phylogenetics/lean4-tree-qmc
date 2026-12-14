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

/-- `supp:thm1`, the proof: the iterations of Algorithm 2 are those of the three kinds. -/
theorem alg2Iterations_eq (t : GeneTree S) :
    alg2Iterations ℓ t = triplesSS ℓ t + triplesSA ℓ t + triplesAA ℓ t := by
  sorry

/-- `supp:thm1`, the proof: "If both `X` and `Y` are singletons, then there is only one unique `v` at which
`B[X, Y]` or `B[Y, X]` are updated because `v` must be the LCA of `X` and `Y`. As a result, ... the
number of triplets for all singleton pairs of `X` and `Y` is `O(a²)`." -/
theorem triplesSS_le (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup)
    (hΛ : ∀ m ∈ t.leaves, ℓ.label m ∈ Λ) : triplesSS ℓ t ≤ numSingletons ℓ Λ ^ 2 := by
  sorry

/-- `supp:thm1`, the proof: "If `X` is a singleton and `Y` is an artificial taxon, the number of `v` is
`O(h)`, where `h` is the height of `T`, because `v` must be one of the ancestors of `X`. In this
case, the number of the triplets is `O(abh)`. The same holds in the case where `Y` is a singleton and
`X` is an artificial taxa." -/
theorem triplesSA_le (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup)
    (hΛ : ∀ m ∈ t.leaves, ℓ.label m ∈ Λ) :
    triplesSA ℓ t ≤ 2 * numSingletons ℓ Λ * numArtificial ℓ Λ * t.height := by
  sorry

/-- `supp:thm1`, the proof: "If both `X` and `Y` are artificial taxa, then the number of `v` is `O(n)`
since `v` could be any inner node in the tree, and hence the number of triplets is `O(b² n)`." -/
theorem triplesAA_le (hΛ : ∀ m ∈ t.leaves, ℓ.label m ∈ Λ) :
    triplesAA ℓ t ≤ numArtificial ℓ Λ ^ 2 * t.leaves.length := by
  sorry

/-- **Theorem 1** (`supp:thm1`): "Let `n` leaves in the gene tree `T`, and let `s` be the number of
leaf labels for the current subproblem. Then, we compute `B` and `G` in `O(s² n)` time using
Algorithms 1-3." -/
theorem theorem1 : ∃ C : ℕ, ∀ {S L : Type} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)
    (Λ : Finset L) (t : GeneTree S), ℓ.IsValid → t.leaves.Nodup →
    (∀ m ∈ t.leaves, ℓ.label m ∈ Λ) → graphCost ℓ Λ t ≤ C * Λ.card ^ 2 * t.leaves.length := by
  sorry

/-- **Theorem 1**, for `k` gene trees (`supp:thm1`; `main:complexity-cases`): "for a subproblem with
`s = a + b` taxa, the quartet graph can be constructed in `O(s² n k)` time by applying this
algorithm to all gene trees". -/
theorem theorem1_trees : ∃ C : ℕ, ∀ {S L : Type} [DecidableEq S] [DecidableEq L]
    (ℓ : Labelling S L) (Λ : Finset L) {k n : ℕ} (ts : Fin k → GeneTree S), ℓ.IsValid →
    (∀ i, (ts i).leaves.Nodup ∧ (ts i).leaves.length = n ∧ ∀ m ∈ (ts i).leaves, ℓ.label m ∈ Λ) →
    ∑ i, graphCost ℓ Λ (ts i) ≤ C * Λ.card ^ 2 * n * k := by
  sorry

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
  sorry

/-- `main:singly-n2`: "Thus, we can compute `B` in `O(n²)` time, provided that `T` is singly
labeled." -/
theorem main_singly_cost : ∃ C : ℕ, ∀ {S : Type} [DecidableEq S] (t : GeneTree S),
    t.leaves.Nodup →
    preprocessingCost (Labelling.trivial S) t.leafSet t + alg2Iterations (Labelling.trivial S) t ≤
      C * t.leaves.length ^ 2 := by
  sorry

end TreeQmc
