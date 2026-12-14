module

public import TreeQmc.Defs
public import TreeQmc.External.MergeSort.Comparisons
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Set.Card

/-!
# Seeking a max cut of the quartet graph (Algorithm 4, Lemma 3, Theorem 2)

Han, Molloy 2023, Methods ("Our approach for cutting the quartet graph runs in `O(s²)` time");
Supplemental Materials, Section 5.5: Algorithm 4 (the rank-two relaxation heuristic of Burer,
Monteiro and Zhang 2002, as MQLib implements it, Dunning et al. 2018), Lemma 3 and Theorem 2.

The proof of Lemma 3 counts the cost of each line of Algorithm 4. The cost model `alg4Cost` takes
these counts as its terms, and the claims behind them are proved here:

* `relaxation W θ`: `f(θ) = ½ G · cos T(θ) = ½ ∑_{i,j} G_{ij} cos(θ_i - θ_j)`, a sum of `s²` terms;
  `hasDerivAt_relaxation`: "`∇f` has a closed form", `∂f/∂θ_k = -∑_j G_{kj} sin(θ_k - θ_j)` for a
  symmetric `G`, again `s` terms per coordinate.
* `angleCut θ γ`: the cut given by the angles `θ` and the angle `γ`, the vertices with
  `θ_i ∈ [γ, γ + π)`; at `γ = 0` the angles in `[0, π)` against those in `[π, 2π)`.
* `ncard_angleCut_image_le`: as `γ` runs over `[0, π)` there are at most `s + 1` cuts, "`O(s)`
  possible cuts from moving the angle so that one vertex switch sides".
* `cutWeight_erase`, `cutWeight_insert`: moving one vertex to the other side changes the weight by
  the weights of its edges, "`O(s)` ... the number of edges affected".

* `sort_cost_le_mergeSortBound`: sorting the `s` angles by merge sort takes at most
  `s ⌈log₂ s⌉` comparisons (`mergeSortBound`), "`O(s log s)` time".

`lemma3` bounds the total of these terms, `O(s²)`.

Theorem 2: the binary search for `α` on `[0, 6]` to precision `0.1` takes `⌈log₂ 60⌉ = 6` steps
(`bisectionSteps`, `supp_thm2_steps`), each running Algorithm 4 on the weights `G - α B`, which the
cost model also charges (`s²` entries; the paper does not count them, and they do not change the
order): `theorem2`, `O(s²)`. The remark after it: on the interval `[0, 4|Q|]` with `|Q| = O(n⁴ k)`
the search takes `O(log n + log k)` steps (`supp_thm2_remark`), which does not change the cost of a
subproblem, dominated by the `O(s² n k)` of Theorem 1 (`supp_thm2_remark_dominated`). -/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Real

variable {s : ℕ}

/-- The relaxation of Algorithm 4: `f(θ) = ½ G · cos T(θ)`, with `[cos T(θ)]_{ij} = cos(θ_i - θ_j)`.
-/
def relaxation (W : Fin s → Fin s → ℝ) (θ : Fin s → ℝ) : ℝ :=
  (∑ i, ∑ j, W i j * Real.cos (θ i - θ j)) / 2

/-- The cut associated with the angles `θ` and the angle `γ`: the vertices with `θ_i ∈ [γ, γ + π)`.
For `γ = 0`, "the cut `C` is given by dividing the angles of `θ` into two groups: `[0, π)` and
`[π, 2π)`". -/
def angleCut (θ : Fin s → ℝ) (γ : ℝ) : Finset (Fin s) :=
  univ.filter fun i => γ ≤ θ i ∧ θ i < γ + Real.pi

/-- The weight of the cut `C`: the total weight of the edges between `C` and the other vertices. -/
def cutWeight (W : Fin s → Fin s → ℝ) (C : Finset (Fin s)) : ℝ := ∑ i ∈ C, ∑ j ∈ Cᶜ, W i j

/-- `supp:lem3`, the proof: "`∇f` has a closed form solution, which also can be evaluated in `O(s²)`
time": for a symmetric `G`, `∂f/∂θ_k = -∑_j G_{kj} sin(θ_k - θ_j)`. -/
theorem hasDerivAt_relaxation {W : Fin s → Fin s → ℝ} (hW : ∀ i j, W i j = W j i)
    (θ : Fin s → ℝ) (k : Fin s) :
    HasDerivAt (fun x => relaxation W (Function.update θ k x))
      (-∑ j, W k j * Real.sin (θ k - θ j)) (θ k) := by
  -- The coordinate `i` of `update θ k x` has derivative `1` in `x` if `i = k`, and `0` otherwise.
  have hu : ∀ i, HasDerivAt (fun x => Function.update θ k x i) (if i = k then 1 else 0) (θ k) := by
    intro i
    by_cases h : i = k
    · subst h
      simp only [Function.update_self, ↓reduceIte]
      exact hasDerivAt_id' _
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const (θ k) (θ i)
  -- Each of the `s²` terms `G_{ij} cos(θ_i - θ_j)`.
  have hterm : ∀ i j, HasDerivAt
      (fun x => W i j * Real.cos (Function.update θ k x i - Function.update θ k x j))
      (W i j * (-Real.sin (θ i - θ j) * ((if i = k then 1 else 0) - (if j = k then 1 else 0))))
      (θ k) := by
    intro i j
    simpa [Function.update_eq_self] using (((hu i).sub (hu j)).cos).const_mul (W i j)
  have hsum := (HasDerivAt.sum fun i (_ : i ∈ univ) =>
    HasDerivAt.sum fun j (_ : j ∈ univ) => hterm i j).div_const 2
  -- The closed form: the terms with `i = k` and those with `j = k` give the same sum, as `G` is
  -- symmetric and `sin` is odd.
  have hsplit : ∀ i j, W i j * (-Real.sin (θ i - θ j) *
      ((if i = k then 1 else 0) - (if j = k then 1 else 0))) =
      (if i = k then -(W i j * Real.sin (θ i - θ j)) else 0) +
        (if j = k then -(W j i * Real.sin (θ j - θ i)) else 0) := by
    intro i j
    have hs : Real.sin (θ i - θ j) = -Real.sin (θ j - θ i) := by
      rw [← Real.sin_neg, neg_sub]
    rw [hW j i]
    split_ifs <;> rw [hs] <;> ring
  convert hsum using 1
  · ext x
    simp [relaxation]
  · simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun i j => if i = k then -(W i j * Real.sin (θ i - θ j)) else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
    ring

/-- `supp:lem3`, the proof: "we can consider `O(s)` possible cuts from moving the angle so that one
vertex switch sides": for angles in `[0, 2π)`, the cuts at the angles `γ ∈ [0, π)` are at most
`s + 1`. -/
theorem ncard_angleCut_image_le {θ : Fin s → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i < 2 * π) :
    (angleCut θ '' Set.Ico 0 π).ncard ≤ s + 1 := by
  classical
  -- As `γ` runs over `[0, π)`, the vertex `i` switches sides once, at `t i`: it leaves the cut
  -- after `θ_i` if `θ_i < π`, and enters it after `θ_i - π` otherwise.
  set t : Fin s → ℝ := fun i => if θ i < π then θ i else θ i - π with ht
  -- The vertices that have switched sides at the angle `γ`.
  set D : ℝ → Finset (Fin s) := fun γ => univ.filter fun i => t i < γ with hD
  have hmem : ∀ γ ∈ Set.Ico 0 π, ∀ i, i ∈ angleCut θ γ ↔ (i ∈ D γ ↔ π ≤ θ i) := by
    rintro γ ⟨hγ0, hγπ⟩ i
    obtain ⟨h0, h2⟩ := hθ i
    simp only [angleCut, hD, ht, mem_filter, mem_univ, true_and]
    by_cases h : θ i < π
    · simp only [h, ite_true]
      constructor
      · rintro ⟨h1, -⟩
        exact ⟨fun h' => absurd h1 (not_le.2 h'), fun h' => absurd h (not_lt.2 h')⟩
      · intro h'
        refine ⟨le_of_not_gt fun h'' => absurd (h'.1 h'') (not_le.2 h), by linarith⟩
    · simp only [h, ite_false]
      have h' : π ≤ θ i := le_of_not_gt h
      constructor
      · rintro ⟨-, h1⟩
        exact ⟨fun _ => h', fun _ => by linarith⟩
      · intro h''
        exact ⟨by linarith, by linarith [h''.2 h']⟩
  -- The cut determines the vertices that have switched sides, hence their number.
  let g : Finset (Fin s) → ℕ := fun C => (univ.filter fun i => (i ∈ C ↔ π ≤ θ i)).card
  have hg : ∀ γ ∈ Set.Ico 0 π, g (angleCut θ γ) = (D γ).card := by
    intro γ hγ
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    rw [mem_filter, hmem γ hγ i]
    simp only [mem_univ, true_and]
    tauto
  -- The vertices switched at `γ` are switched at every `γ' ≥ γ`: the sets form a chain.
  have hmono : ∀ γ γ', γ ≤ γ' → D γ ⊆ D γ' := by
    intro γ γ' h i hi
    simp only [hD, mem_filter, mem_univ, true_and] at hi ⊢
    linarith
  have hinj : Set.InjOn g (angleCut θ '' Set.Ico 0 π) := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ heq
    rw [hg γ hγ, hg γ' hγ'] at heq
    have hDeq : D γ = D γ' := by
      rcases le_total γ γ' with h | h
      · exact Finset.eq_of_subset_of_card_le (hmono _ _ h) heq.ge
      · exact (Finset.eq_of_subset_of_card_le (hmono _ _ h) heq.le).symm
    ext i
    rw [hmem γ hγ i, hmem γ' hγ' i, hDeq]
  have hmaps : ∀ C ∈ angleCut θ '' Set.Ico 0 π, g C ∈ (↑(range (s + 1)) : Set ℕ) := by
    rintro _ ⟨γ, -, rfl⟩
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
  calc (angleCut θ '' Set.Ico 0 π).ncard ≤ (↑(range (s + 1)) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn g hmaps hinj
    _ = s + 1 := by rw [Set.ncard_coe_finset, card_range]

/-- `supp:lem3`, the proof: "The weight of the new cut can be computed in `O(s)` time because this
is the number of edges affected by moving a single vertex to the other side of the cut." Moving `i`
out of `C`. -/
theorem cutWeight_erase {W : Fin s → Fin s → ℝ} (hW : ∀ i j, W i j = W j i) {C : Finset (Fin s)}
    {i : Fin s} (hi : i ∈ C) :
    cutWeight W (C.erase i) = cutWeight W C - ∑ j ∈ Cᶜ, W i j + ∑ j ∈ C.erase i, W i j := by
  have hi' : i ∉ Cᶜ := fun h => (mem_compl.1 h) hi
  -- The edges from `C.erase i` to the other side: those to `i`, and those to `Cᶜ`.
  have h1 : cutWeight W (C.erase i) =
      ∑ j ∈ C.erase i, W i j + ∑ a ∈ C.erase i, ∑ b ∈ Cᶜ, W a b := by
    rw [cutWeight, compl_erase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_insert hi', hW]
  -- The edges from `C` to `Cᶜ`: those from `i`, and those from `C.erase i`.
  have h2 : cutWeight W C = ∑ j ∈ Cᶜ, W i j + ∑ a ∈ C.erase i, ∑ b ∈ Cᶜ, W a b :=
    (Finset.add_sum_erase C (fun a => ∑ b ∈ Cᶜ, W a b) hi).symm
  rw [h1, h2]
  ring

/-- `supp:lem3`, the proof: moving `i` into `C`. -/
theorem cutWeight_insert {W : Fin s → Fin s → ℝ} (hW : ∀ i j, W i j = W j i) {C : Finset (Fin s)}
    {i : Fin s} (hi : i ∉ C) :
    cutWeight W (insert i C) = cutWeight W C - ∑ j ∈ C, W i j + ∑ j ∈ Cᶜ.erase i, W i j := by
  -- Moving `i` back out of `insert i C` gives `C`.
  have h := cutWeight_erase hW (mem_insert_self i C)
  rw [erase_insert hi, compl_insert] at h
  rw [h]
  ring

/-- `supp:lem3`, the proof: "sorting the elements of `θ`, which if can done with a reasonable method
takes `O(s log s)` time". The charge `mergeSortBound s` of line 6 bounds the comparisons of merge
sort on the `s` angles, which returns them sorted (`External.MergeSort.sort_spec`). -/
theorem sort_cost_le_mergeSortBound (θ : List ℝ) :
    List.Pairwise (· ≤ ·) (Cslib.Algorithms.Lean.TimeM.mergeSort θ).ret ∧
      (Cslib.Algorithms.Lean.TimeM.mergeSort θ).ret.Perm θ ∧
      (Cslib.Algorithms.Lean.TimeM.mergeSort θ).time ≤ mergeSortBound θ.length :=
  External.MergeSort.sort_spec θ

/-- **Lemma 3** (`supp:lem3`): "The time complexity of computing an approximate max-cut with
Algorithm 4 is `O(s²)`", with `N = 10` and `M = 200` as in the implementation. The cost model
`alg4Cost` has the proof's count of each line as its terms (`hasDerivAt_relaxation`,
`ncard_angleCut_image_le`, `cutWeight_erase`, `sort_cost_le_mergeSortBound` prove what they rest
on); this is the bound on their total. -/
theorem lemma3 : ∃ C : ℕ, ∀ s, 1 ≤ s → alg4Cost mergeSortBound 10 200 s ≤ C * s ^ 2 := by
  refine ⟨4061, fun s hs => ?_⟩
  have hs2 : s ≤ s ^ 2 := by nlinarith
  -- Line 5: `M = 200` steps of gradient descent, each evaluating `f` and `∇f`, `s²` terms each.
  have hgd : 200 * (2 * s ^ 2) = 400 * s ^ 2 := by ring
  -- Line 6: sorting the angles, `s ⌈log₂ s⌉ ≤ s²` comparisons.
  have hsort : mergeSortBound s ≤ s ^ 2 := by
    have hclog : Nat.clog 2 s ≤ s := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    calc mergeSortBound s = s * Nat.clog 2 s := rfl
      _ ≤ s * s := Nat.mul_le_mul_left _ hclog
      _ = s ^ 2 := (sq s).symm
  -- Line 7: the cut at angle `0` in `O(s)`, its weight in `O(s²)`.
  have hcut : s + s ^ 2 ≤ 2 * s ^ 2 := by omega
  -- Lines 9-19: at most `s + 1` cuts, each updated in `O(s)`.
  have hmove : (s + 1) * s ≤ 2 * s ^ 2 := by nlinarith
  -- Each of the `N = 10` restarts is `O(s²)`, and so is line 1.
  have hrestart : s + 200 * (2 * s ^ 2) + mergeSortBound s + (s + s ^ 2) + (s + 1) * s ≤
      406 * s ^ 2 := by omega
  calc alg4Cost mergeSortBound 10 200 s
      = s + 10 * (s + 200 * (2 * s ^ 2) + mergeSortBound s + (s + s ^ 2) + (s + 1) * s) := rfl
    _ ≤ s ^ 2 + 10 * (406 * s ^ 2) := by omega
    _ = 4061 * s ^ 2 := by ring

/-- `bisectionSteps len ε` halvings bring the length to `ε`, and fewer do not. -/
theorem bisectionSteps_spec {len ε : ℝ} (hε : 0 < ε) (hlen : ε ≤ len) :
    len / 2 ^ bisectionSteps len ε ≤ ε ∧ ∀ k < bisectionSteps len ε, ε < len / 2 ^ k := by
  have hlen0 : 0 < len := hε.trans_le hlen
  have hr : 0 < len / ε := div_pos hlen0 hε
  constructor
  · have h1 : Real.logb 2 (len / ε) ≤ bisectionSteps len ε := Nat.le_ceil _
    rw [Real.logb_le_iff_le_rpow (by norm_num) hr, Real.rpow_natCast, div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro k hk
    have h1 : (k : ℝ) < Real.logb 2 (len / ε) := Nat.lt_ceil.1 hk
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hr, Real.rpow_natCast, lt_div_iff₀ hε] at h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

/-- `supp:thm2`, the proof: "we search for `α` on the interval `[0, 6]` for a fixed level of
precision (0.1), so the search terminates after `log₂((6 - 0)/0.1)` steps": six. -/
theorem supp_thm2_steps : bisectionSteps 6 (1 / 10) = 6 := by
  have h60 : (6 : ℝ) / (1 / 10) = 60 := by norm_num
  rw [bisectionSteps, h60, Nat.ceil_eq_iff (by norm_num)]
  constructor
  · -- `2⁵ = 32 < 60`
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num),
      show ((6 - 1 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  · -- `60 ≤ 2⁶ = 64`
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), Real.rpow_natCast]
    norm_num

/-- **Theorem 2** (`supp:thm2`): "our approach for seeking a max-cut of the quartet graph has time
complexity `O(s²)`": a constant number of steps of the binary search (`supp_thm2_steps`), each of
`O(s²)` (Lemma 3, and the `s²` entries of `G - α B`). -/
theorem theorem2 : ∃ C : ℕ, ∀ s, 1 ≤ s → cutCost s ≤ C * s ^ 2 := by
  obtain ⟨C, hC⟩ := lemma3
  refine ⟨6 * (1 + C), fun s hs => ?_⟩
  -- Six steps of the binary search, each forming `G - α B` (`s²` entries) and running
  -- Algorithm 4 (`O(s²)`, Lemma 3).
  calc cutCost s = 6 * (s ^ 2 + alg4Cost mergeSortBound 10 200 s) := by
        rw [cutCost, supp_thm2_steps]
    _ ≤ 6 * (s ^ 2 + C * s ^ 2) := by gcongr; exact hC s hs
    _ = 6 * (1 + C) * s ^ 2 := by ring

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
  -- `|Q| = O(n⁴ k)`.
  have hchoose : n.choose 4 * k ≤ n ^ 4 * k := Nat.mul_le_mul_right _ (Nat.choose_le_pow n 4)
  refine ⟨hchoose, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ0 : (0 : ℝ) < 4 * Q := hε.trans_le hQε
  have hr : 1 ≤ 4 * (Q : ℝ) / ε := (one_le_div hε).2 hQε
  have hQle : (Q : ℝ) ≤ n ^ 4 * k := by exact_mod_cast hQ.trans hchoose
  -- The search on `[0, 4|Q|]` takes `⌈log₂ (4|Q| / ε)⌉ < log₂ (4|Q| / ε) + 1` steps.
  have h1 : (bisectionSteps (4 * Q) ε : ℝ) < Real.logb 2 (4 * Q / ε) + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hr)
  have h2 : Real.logb 2 (4 * Q / ε) ≤ Real.logb 2 (n ^ 4 * k * (4 / ε)) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    rw [mul_div_assoc', mul_comm _ (4 : ℝ)]
    gcongr
  have h3 : Real.logb 2 (n ^ 4 * k * (4 / ε)) =
      4 * Real.logb 2 n + Real.logb 2 k + Real.logb 2 (4 / ε) := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow]
    push_cast
    ring
  linarith

/-- `supp:thm2-remark`: "This revision would increase the time complexity of our approach for
seeking a max-cut of the quartet graph to `O(s² log n + s² log k)`. However, it would not change the
time complexity of TREE-QMC because the dominant cost for each subproblem would still be the time to
compute the quartet graph from the gene trees (see Theorem 1)." -/
theorem supp_thm2_remark_dominated (s n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    s ^ 2 * (Nat.log 2 n + Nat.log 2 k) ≤ 2 * (s ^ 2 * n * k) := by
  have h1 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have h2 : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  have h3 : n + k ≤ 2 * (n * k) := by nlinarith
  calc s ^ 2 * (Nat.log 2 n + Nat.log 2 k) ≤ s ^ 2 * (2 * (n * k)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (s ^ 2 * n * k) := by ring

end TreeQmc
