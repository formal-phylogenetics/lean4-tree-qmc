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
`(2^p + 2)/2 + 1 = 2^(p-1) + 2` if the division is balanced". These are the sizes, `2^(p-i) + 2` at
depth `i`, that `theorem3` takes for a perfectly balanced division. -/
theorem supp_thm3_sizes {p : ℕ} (hp : 1 ≤ p) : (2 ^ p + 2) / 2 + 1 = 2 ^ (p - 1) + 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  generalize 2 ^ q = m
  omega

/-- `supp:thm3`, the proof: `∑_{i=0}^p 2^i (2^(p-i) + 2)² = 2^p (2^(p+1) - 1) + 2^(p+2) (p + 1) +
2^(p+3) - 4`. -/
theorem supp_thm3_sum (p : ℕ) :
    ∑ i ∈ range (p + 1), 2 ^ i * (2 ^ (p - i) + 2) ^ 2 =
      2 ^ p * (2 ^ (p + 1) - 1) + 2 ^ (p + 2) * (p + 1) + 2 ^ (p + 3) - 4 := by
  -- Each term: `2^i (2^(p-i) + 2)² = 2^(2(p-i)+i) + 2^(p-i+2+i) + 2^(2+i)`.
  have hterm : ∀ i ∈ range (p + 1), 2 ^ i * (2 ^ (p - i) + 2) ^ 2 =
      2 ^ p * 2 ^ (p - i) + 2 ^ (p + 2) + 4 * 2 ^ i := by
    intro i hi
    have hip : i ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have h : 2 ^ p = 2 ^ i * 2 ^ (p - i) := by rw [← pow_add, Nat.add_sub_cancel' hip]
    rw [pow_add, h]
    ring
  -- The geometric sums `∑_{i=0}^p 2^(p-i) = ∑_{i=0}^p 2^i = 2^(p+1) - 1`.
  have hgeom : ∀ m, ∑ i ∈ range m, 2 ^ i + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [sum_range_succ, pow_succ]; omega
  have hrefl : ∑ i ∈ range (p + 1), 2 ^ (p - i) = ∑ i ∈ range (p + 1), 2 ^ i := by
    rw [← Finset.sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    congr 1
    omega
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hrefl, sum_const,
    card_range, smul_eq_mul]
  have hG := hgeom (p + 1)
  have e1 : 2 ^ (p + 1) - 1 = ∑ i ∈ range (p + 1), 2 ^ i := by omega
  have e2 : 2 ^ (p + 3) = 4 * (∑ i ∈ range (p + 1), 2 ^ i + 1) := by rw [hG]; ring
  rw [e1, e2, mul_comm (p + 1)]
  generalize ∑ i ∈ range (p + 1), 2 ^ i = G
  generalize 2 ^ p * G = a
  generalize 2 ^ (p + 2) * (p + 1) = b
  omega

/-- `supp:thm3`, the proof: the sum is `O(2^(2p))`, at most `14 n²` for `n = 2^p + 2`. -/
private lemma lbl_sum_le (p : ℕ) :
    2 ^ p * (2 ^ (p + 1) - 1) + 2 ^ (p + 2) * (p + 1) + 2 ^ (p + 3) - 4 ≤ 14 * (2 ^ p + 2) ^ 2 := by
  have hp : p + 1 ≤ 2 ^ p := Nat.lt_two_pow_self
  have e1 : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
  have e2 : 2 ^ (p + 2) = 4 * 2 ^ p := by ring
  have e3 : 2 ^ (p + 3) = 8 * 2 ^ p := by ring
  rw [e1, e2, e3]
  generalize 2 ^ p = a at hp ⊢
  calc a * (2 * a - 1) + 4 * a * (p + 1) + 8 * a - 4
      ≤ a * (2 * a - 1) + 4 * a * (p + 1) + 8 * a := Nat.sub_le _ _
    _ ≤ a * (2 * a) + 4 * a * a + 8 * a := by
        gcongr
        exact Nat.sub_le _ _
    _ ≤ 14 * (a + 2) ^ 2 := by nlinarith

/-- **Theorem 3** (`supp:thm3`): "Let `n` be the number of species, and let `k` be the number of gene
trees. TREE-QMC has time complexity `O(n³ k)` if subproblems are produced in a perfectly balanced
fashion." On `n = 2^p + 2` species, with `k ≥ 1` gene trees on all the species, and at each depth
`i ≤ p` the `2^i` subproblems `(i, j)` of `2^(p-i) + 2` taxa, labelled by `ℓ i j` with labels
`Λ i j`, the cost of building their quartet graphs and seeking their cuts is `O(n³ k)`. The sizes of
the subproblems, those of a perfectly balanced division (`supp_thm3_sizes`), are a hypothesis; the
proof is the paper's: Theorems 1 and 2 for each subproblem, then the sum (`supp_thm3_sum`). -/
theorem theorem3 : ∃ C : ℕ, ∀ (p k : ℕ) {S L : Type} [Fintype S] [DecidableEq S] [DecidableEq L]
    (ts : Fin k → GeneTree S) (ℓ : ℕ → ℕ → Labelling S L) (Λ : ℕ → ℕ → Finset L),
    Fintype.card S = 2 ^ p + 2 → 1 ≤ k →
    (∀ q, (ts q).leaves.Nodup ∧ (ts q).leafSet = univ) →
    (∀ i ≤ p, ∀ j < 2 ^ i, (ℓ i j).IsValid ∧ (Λ i j).card = 2 ^ (p - i) + 2 ∧
      ∀ m, (ℓ i j).label m ∈ Λ i j) →
    ∑ i ∈ range (p + 1), ∑ j ∈ range (2 ^ i),
      (∑ q, graphCost (ℓ i j) (Λ i j) (ts q) + cutCost (Λ i j).card) ≤
        C * (2 ^ p + 2) ^ 3 * k := by
  obtain ⟨C1, hC1⟩ := theorem1
  obtain ⟨C2, hC2⟩ := theorem2
  refine ⟨14 * (C1 + C2), fun p k S L _ _ _ ts ℓ Λ hS hk hts hsub => ?_⟩
  -- Every gene tree has the `n = 2^p + 2` species as leaves.
  have hlen : ∀ q, (ts q).leaves.length = 2 ^ p + 2 := by
    intro q
    rw [← List.toFinset_card_of_nodup (hts q).1, ← hS, ← card_univ, ← (hts q).2]
    rfl
  -- The work on a subproblem of size `s`: `O(s² n k)` to build the quartet graph (Theorem 1) and
  -- `O(s²)` to seek its cut (Theorem 2).
  have hwork : ∀ i ≤ p, ∀ j < 2 ^ i,
      ∑ q, graphCost (ℓ i j) (Λ i j) (ts q) + cutCost (Λ i j).card ≤
        (C1 + C2) * (2 ^ (p - i) + 2) ^ 2 * (2 ^ p + 2) * k := by
    intro i hi j hj
    obtain ⟨hv, hcard, hlab⟩ := hsub i hi j hj
    have hg : ∀ q, graphCost (ℓ i j) (Λ i j) (ts q) ≤ C1 * (2 ^ (p - i) + 2) ^ 2 * (2 ^ p + 2) := by
      intro q
      have := hC1 (ℓ i j) (Λ i j) (ts q) hv (hts q).1 (fun m _ => hlab m)
      rwa [hcard, hlen q] at this
    have hc : cutCost (Λ i j).card ≤ C2 * (2 ^ (p - i) + 2) ^ 2 := by
      have hs : 1 ≤ (Λ i j).card := by rw [hcard]; exact Nat.succ_le_of_lt (by positivity)
      calc cutCost (Λ i j).card ≤ C2 * (Λ i j).card ^ 2 := hC2 _ hs
        _ = C2 * (2 ^ (p - i) + 2) ^ 2 := by rw [hcard]
    have hsum : ∑ q, graphCost (ℓ i j) (Λ i j) (ts q) ≤
        C1 * (2 ^ (p - i) + 2) ^ 2 * (2 ^ p + 2) * k := by
      calc ∑ q, graphCost (ℓ i j) (Λ i j) (ts q)
          ≤ ∑ _q : Fin k, C1 * (2 ^ (p - i) + 2) ^ 2 * (2 ^ p + 2) := sum_le_sum fun q _ => hg q
        _ = C1 * (2 ^ (p - i) + 2) ^ 2 * (2 ^ p + 2) * k := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hnk : 1 ≤ (2 ^ p + 2) * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hc' : cutCost (Λ i j).card ≤ C2 * (2 ^ (p - i) + 2) ^ 2 * ((2 ^ p + 2) * k) :=
      hc.trans (Nat.le_mul_of_pos_right _ hnk)
    calc ∑ q, graphCost (ℓ i j) (Λ i j) (ts q) + cutCost (Λ i j).card
        ≤ C1 * (2 ^ (p - i) + 2) ^ 2 * (2 ^ p + 2) * k +
            C2 * (2 ^ (p - i) + 2) ^ 2 * ((2 ^ p + 2) * k) := add_le_add hsum hc'
      _ = (C1 + C2) * (2 ^ (p - i) + 2) ^ 2 * (2 ^ p + 2) * k := by ring
  -- `T(2^p + 2) = ∑_{i=0}^p 2^i f(2^(p-i) + 2)`.
  calc ∑ i ∈ range (p + 1), ∑ j ∈ range (2 ^ i),
        (∑ q, graphCost (ℓ i j) (Λ i j) (ts q) + cutCost (Λ i j).card)
      ≤ ∑ i ∈ range (p + 1), ∑ _j ∈ range (2 ^ i),
          (C1 + C2) * (2 ^ (p - i) + 2) ^ 2 * (2 ^ p + 2) * k :=
        sum_le_sum fun i hi => sum_le_sum fun j hj =>
          hwork i (Nat.lt_succ_iff.1 (mem_range.1 hi)) j (mem_range.1 hj)
    _ = (C1 + C2) * (2 ^ p + 2) * k * ∑ i ∈ range (p + 1), 2 ^ i * (2 ^ (p - i) + 2) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_const, card_range, smul_eq_mul]
        ring
    _ = (C1 + C2) * (2 ^ p + 2) * k *
          (2 ^ p * (2 ^ (p + 1) - 1) + 2 ^ (p + 2) * (p + 1) + 2 ^ (p + 3) - 4) := by
        rw [supp_thm3_sum]
    _ ≤ (C1 + C2) * (2 ^ p + 2) * k * (14 * (2 ^ p + 2) ^ 2) := by
        gcongr
        exact lbl_sum_le p
    _ = 14 * (C1 + C2) * (2 ^ p + 2) ^ 3 * k := by ring

end TreeQmc
