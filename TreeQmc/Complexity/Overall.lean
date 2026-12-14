module

public import TreeQmc.Complexity.GraphCost
public import TreeQmc.Complexity.MaxCut

/-!
# TREE-QMC runs in `O(n³ k)` on perfectly balanced divisions (Theorem 3)

Han, Molloy 2023, Methods ("Overall, the divide-and-conquer algorithm runs in `O(n³ k)` time
(Theorem 3 in the Supplemental Materials) if the division into subproblems is perfectly balanced");
Supplemental Materials, Section 5.5, Theorem 3 and its proof.

A subproblem with `s` taxa costs, on `k` gene trees with `n` leaves, the construction of its
quartet graph (`graphCost` for each gene tree, Theorem 1) and the search for its cut (`cutCost`,
Theorem 2). On `n = 2^p + 2` species, a perfectly balanced division has, at depth `i ≤ p`, `2^i`
subproblems of `2^(p-i) + 2` taxa each (`supp_thm3_sizes`: a subproblem of size `2^p + 2` "is
divided into two subproblems of size `(2^p + 2)/2 + 1 = 2^(p-1) + 2`").

* `supp_thm3_sum`: the sum of the proof, `∑_{i=0}^p 2^i (2^(p-i) + 2)² =
  2^p (2^(p+1) - 1) + 2^(p+2) (p + 1) + 2^(p+3) - 4`.
* `theorem3`: **Theorem 3**: whatever the subproblems' labels and gene trees, the total cost is at
  most `C n³ k`.
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

/-- `supp:thm3`, the proof: "a subproblem of size `2^p + 2` is divided into two subproblems of size
`(2^p + 2)/2 + 1 = 2^(p-1) + 2` if the division is balanced". -/
theorem supp_thm3_sizes {p : ℕ} (hp : 1 ≤ p) : (2 ^ p + 2) / 2 + 1 = 2 ^ (p - 1) + 2 := by
  sorry

/-- `supp:thm3`, the proof: `∑_{i=0}^p 2^i (2^(p-i) + 2)² = 2^p (2^(p+1) - 1) + 2^(p+2) (p + 1) +
2^(p+3) - 4`. -/
theorem supp_thm3_sum (p : ℕ) :
    ∑ i ∈ range (p + 1), 2 ^ i * (2 ^ (p - i) + 2) ^ 2 =
      2 ^ p * (2 ^ (p + 1) - 1) + 2 ^ (p + 2) * (p + 1) + 2 ^ (p + 3) - 4 := by
  sorry

/-- **Theorem 3** (`supp:thm3`): "Let `n` be the number of species, and let `k` be the number of gene
trees. TREE-QMC has time complexity `O(n³ k)` if subproblems are produced in a perfectly balanced
fashion." On `n = 2^p + 2` species, with `k ≥ 1` gene trees on all the species, and at each depth
`i ≤ p` the `2^i` subproblems `(i, j)` of `2^(p-i) + 2` taxa, labelled by `ℓ i j` with labels
`Λ i j`, the cost of building their quartet graphs and seeking their cuts is `O(n³ k)`. -/
theorem theorem3 : ∃ C : ℕ, ∀ (p k : ℕ) {S L : Type} [Fintype S] [DecidableEq S] [DecidableEq L]
    (ts : Fin k → GeneTree S) (ℓ : ℕ → ℕ → Labelling S L) (Λ : ℕ → ℕ → Finset L),
    Fintype.card S = 2 ^ p + 2 → 1 ≤ k →
    (∀ q, (ts q).leaves.Nodup ∧ (ts q).leafSet = univ) →
    (∀ i ≤ p, ∀ j < 2 ^ i, (ℓ i j).IsValid ∧ (Λ i j).card = 2 ^ (p - i) + 2 ∧
      ∀ m, (ℓ i j).label m ∈ Λ i j) →
    ∑ i ∈ range (p + 1), ∑ j ∈ range (2 ^ i),
      (∑ q, graphCost (ℓ i j) (Λ i j) (ts q) + cutCost (Λ i j).card) ≤
        C * (2 ^ p + 2) ^ 3 * k := by
  sorry

end TreeQmc
