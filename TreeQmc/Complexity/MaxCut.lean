module

public import TreeQmc.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Set.Card

/-!
# Seeking a max cut of the quartet graph (Algorithm 4, Lemma 3, Theorem 2)

Han, Molloy 2023, Methods ("Our approach for cutting the quartet graph runs in `O(s²)` time");
Supplemental Materials, Section 5.5: Algorithm 4 (the rank-two relaxation heuristic of Burer,
Monteiro and Zhang 2002, as MQLib implements it, Dunning et al. 2018), Lemma 3 and Theorem 2.

The mathematics that the proof of Lemma 3 uses:

* `relaxation W θ`: `f(θ) = ½ G · cos T(θ) = ½ ∑_{i,j} G_{ij} cos(θ_i - θ_j)`, a sum of `s²` terms;
  `hasDerivAt_relaxation`: "`∇f` has a closed form", `∂f/∂θ_k = -∑_j G_{kj} sin(θ_k - θ_j)` for a
  symmetric `G`, again `s` terms per coordinate.
* `angleCut θ γ`: the cut given by the angles `θ` and the angle `γ`, the vertices with
  `θ_i ∈ [γ, γ + π)`; at `γ = 0` the angles in `[0, π)` against those in `[π, 2π)`.
* `ncard_angleCut_image_le`: as `γ` runs over `[0, π)` there are at most `s + 1` cuts, "`O(s)`
  possible cuts from moving the angle so that one vertex switch sides".
* `cutWeight_erase`, `cutWeight_insert`: moving one vertex to the other side changes the weight by
  the weights of its edges, "`O(s)` ... the number of edges affected".

The cost model counts the terms of the sums evaluated and the vertices moved: `alg4Cost`, with
sorting by merge sort, at most `s ⌈log₂ s⌉` comparisons (`mergeSortBound`). `lemma3`: `O(s²)`.

Theorem 2: the binary search for `α` on `[0, 6]` to precision `0.1` takes `⌈log₂ 60⌉ = 6` steps
(`bisectionSteps`, `supp_thm2_steps`), each forming the weights `G - α B` and running Algorithm 4:
`theorem2`, `O(s²)`. The remark after it: on the interval `[0, 4|Q|]` with `|Q| = O(n⁴ k)` the search
takes `O(log n + log k)` steps (`supp_thm2_remark`), which does not change the cost of a
subproblem, dominated by the `O(s² n k)` of Theorem 1 (`supp_thm2_remark_dominated`).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Real

variable {s : ℕ}

/-- `supp:lem3`, the proof: "`∇f` has a closed form solution, which also can be evaluated in `O(s²)` time": for a symmetric
`G`, `∂f/∂θ_k = -∑_j G_{kj} sin(θ_k - θ_j)`. -/
theorem hasDerivAt_relaxation {W : Fin s → Fin s → ℝ} (hW : ∀ i j, W i j = W j i)
    (θ : Fin s → ℝ) (k : Fin s) :
    HasDerivAt (fun x => relaxation W (Function.update θ k x))
      (-∑ j, W k j * Real.sin (θ k - θ j)) (θ k) := by
  sorry

/-- `supp:lem3`, the proof: "we can consider `O(s)` possible cuts from moving the angle so that one vertex
switch sides": for angles in `[0, 2π)`, the cuts at the angles `γ ∈ [0, π)` are at most `s + 1`. -/
theorem ncard_angleCut_image_le {θ : Fin s → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i < 2 * π) :
    (angleCut θ '' Set.Ico 0 π).ncard ≤ s + 1 := by
  sorry

/-- `supp:lem3`, the proof: "The weight of the new cut can be computed in `O(s)` time because this is the
number of edges affected by moving a single vertex to the other side of the cut." Moving `i` out of
`C`. -/
theorem cutWeight_erase {W : Fin s → Fin s → ℝ} (hW : ∀ i j, W i j = W j i) {C : Finset (Fin s)}
    {i : Fin s} (hi : i ∈ C) :
    cutWeight W (C.erase i) = cutWeight W C - ∑ j ∈ Cᶜ, W i j + ∑ j ∈ C.erase i, W i j := by
  sorry

/-- `supp:lem3`, the proof: moving `i` into `C`. -/
theorem cutWeight_insert {W : Fin s → Fin s → ℝ} (hW : ∀ i j, W i j = W j i) {C : Finset (Fin s)}
    {i : Fin s} (hi : i ∉ C) :
    cutWeight W (insert i C) = cutWeight W C - ∑ j ∈ C, W i j + ∑ j ∈ Cᶜ.erase i, W i j := by
  sorry

/-- **Lemma 3** (`supp:lem3`): "The time complexity of computing an approximate max-cut with
Algorithm 4 is `O(s²)`", with `N = 10` and `M = 200` as in the implementation. -/
theorem lemma3 : ∃ C : ℕ, ∀ s, 1 ≤ s → alg4Cost mergeSortBound 10 200 s ≤ C * s ^ 2 := by
  sorry

/-- `bisectionSteps len ε` halvings bring the length to `ε`, and fewer do not. -/
theorem bisectionSteps_spec {len ε : ℝ} (hε : 0 < ε) (hlen : ε ≤ len) :
    len / 2 ^ bisectionSteps len ε ≤ ε ∧ ∀ k < bisectionSteps len ε, ε < len / 2 ^ k := by
  sorry

/-- `supp:thm2`, the proof: "we search for `α` on the interval `[0, 6]` for a fixed level of precision
(0.1), so the search terminates after `log₂((6 - 0)/0.1)` steps": six. -/
theorem supp_thm2_steps : bisectionSteps 6 (1 / 10) = 6 := by
  sorry

/-- **Theorem 2** (`supp:thm2`): "our approach for seeking a max-cut of the quartet graph has time
complexity `O(s²)`". -/
theorem theorem2 : ∃ C : ℕ, ∀ s, 1 ≤ s → cutCost s ≤ C * s ^ 2 := by
  sorry

/-- `supp:thm2-remark`: "we build the quartet graph from `k` gene trees on `n` species, so
`|Q| = O(n⁴ k)`. If we revised our approach to search for `α` on the associated interval for a fixed
level of precision, it would terminate after `log n + log k` steps": the quartets of `k` gene trees
on `n` species, counted with their multiplicities, are `C(n, 4) k ≤ n⁴ k`, and the search on
`[0, 4|Q|]` to precision `ε` takes at most `4 log₂ n + log₂ k + log₂ (4 / ε) + 1` steps. -/
theorem supp_thm2_remark {ε : ℝ} (hε : 0 < ε) {n k Q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hQ : Q ≤ n.choose 4 * k) (hQε : ε ≤ 4 * Q) :
    n.choose 4 * k ≤ n ^ 4 * k ∧
      (bisectionSteps (4 * Q) ε : ℝ) ≤
        4 * Real.logb 2 n + Real.logb 2 k + Real.logb 2 (4 / ε) + 1 := by
  sorry

/-- `supp:thm2-remark`: "This revision would increase the time complexity of our approach for
seeking a max-cut of the quartet graph to `O(s² log n + s² log k)`. However, it would not change the
time complexity of TREE-QMC because the dominant cost for each subproblem would still be the time to
compute the quartet graph from the gene trees (see Theorem 1)." -/
theorem supp_thm2_remark_dominated (s n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    s ^ 2 * (Nat.log 2 n + Nat.log 2 k) ≤ 2 * (s ^ 2 * n * k) := by
  sorry

end TreeQmc
