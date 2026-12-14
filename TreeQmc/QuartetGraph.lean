module

public import TreeQmc.Labels
public import TreeQmc.Foundations.Quartets
import TreeQmc.Importance

/-!
# The quartet graph, built from weighted quartets or directly from gene trees

Han, Molloy 2023, Methods: "Review of wQMC", "TREE-QMC: quartet weight normalization",
"Normalizing quartet weights while computing the bad edges".

**wQMC's quartet graph.** For weights `w` on the quartet trees on the labels, each quartet tree
`A, B | C, D` adds its weight to the bad edges `(A, B)`, `(C, D)` and to the good edges `(A, C)`,
`(A, D)`, `(B, C)`, `(B, D)`: `badEdge w`, `goodEdge w`. A cut between a set `E` of labels and the
rest has the objective `∑_{(X, Y) ∈ C} (G[X, Y] - α B[X, Y])`: `cutObjective`.

**The weights of TREE-QMC.** For a gene tree `t` whose leaves are species, relabelled by a
`Labelling`: `f0` (Eq. 1), `f1` (Eq. 2) and `f` (Eq. 3), the weights of a quartet `M, N | O, P` on
labels; `quartetWeight ts q` is `f` summed over the gene trees `ts`, for any way of writing `q`
(`quartetWeight_eq`).

**The graph from the gene trees.** `bad ℓ t X Y` (`B[X, Y]`, Eq. 13 and the first line of the proof
of Lemma 5) and `good ℓ t X Y` (`G[X, Y]`): the total weight `I(m) I(n) I(z) I(w)` of the quartets
`m, n | z, w` displayed by `t`, with `m` labelled `X`, `n` labelled `Y`, and `z, w` labelled by
two other distinct labels, in which `X, Y` are siblings, or are not. `badEdge_quartetWeight` and
`goodEdge_quartetWeight`: summed over the gene trees, they are wQMC's graph for the weights
`quartetWeight`, which is what TREE-QMC computes without listing the quartets.

**Normalization.** `main_votes_singletons`, `main_votes_artificial`, `main_eq3_eq2`,
`main_eq3_eq1`, `equation4`, `main_one_vote`; `quartetWeight_treesOn`: the same on the weights of
the quartet graph; `main_n2_normalizes`: the importance values of Eq. 5 normalize the weights.

**The subproblem of a bipartition.** `sideLabelling E`: the labels of the subproblem on the side `E`
of a bipartition, the species of `E` and an artificial taxon (`none`) for the others.
`supp_deferred`: relabelling the gene trees (TREE-QMC) gives the same weights, without
normalization, as relabelling the deferred quartets and summing the multiples (wQMC).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics

variable {S L : Type*} [DecidableEq S] [DecidableEq L]

/-! ### Pairs and quartet trees on four labels -/

/-- Two pairs are equal when their elements agree in some order. -/
private lemma qg_pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]

/-- Four distinct elements form a set of four. -/
private lemma qg_card_four {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

/-- The pairs `{a, b}` and `{c, d}` are the cherries of a quartet tree exactly when `a, b, c, d`
are distinct. -/
private lemma qg_isQuartetTree_iff {a b c d : L} :
    IsQuartetTree ({{a, b}, {c, d}} : Finset (Finset L)) ↔
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  constructor
  · rintro ⟨h2, hc, hd⟩
    have hab : a ≠ b := by
      rintro rfl
      have := hc {a, a} (by simp)
      simp at this
    have hcd : c ≠ d := by
      rintro rfl
      have := hc {c, c} (by simp)
      simp at this
    have hne : ({a, b} : Finset L) ≠ {c, d} := by
      intro h
      rw [h] at h2
      simp at h2
    have hdis := hd {a, b} (by simp) {c, d} (by simp) hne
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hdis
    exact ⟨hab, hdis.1.1, hdis.1.2, hdis.2.1, hdis.2.2, hcd⟩
  · rintro ⟨hab, hac, had, hbc, hbd, hcd⟩
    exact (quartetTree a b c d (qg_card_four hab hac had hbc hbd hcd)).property

/-! ### wQMC's quartet graph -/

section Graph

variable [Fintype L]

/-- The weight of the bad edge `(X, Y)` of wQMC's quartet graph for the weighted quartet trees
`w`: the total weight of the quartet trees in which `X, Y` form a cherry (Methods, "Review of
wQMC"). -/
def badEdge (w : QuartetTree L → ℝ) (X Y : L) : ℝ :=
  ∑ q, if ({X, Y} : Finset L) ∈ q.val then w q else 0

open scoped Classical in
/-- The weight of the good edge `(X, Y)` of wQMC's quartet graph: the total weight of the quartet
trees in which `X` and `Y` are in different cherries. -/
def goodEdge (w : QuartetTree L → ℝ) (X Y : L) : ℝ :=
  ∑ q, if Separated q X Y then w q else 0

/-- The objective of wQMC for the cut between the labels `E` and the others:
`∑_{(X, Y) ∈ C} (G[X, Y] - α B[X, Y])`. -/
def cutObjective (G B : L → L → ℝ) (α : ℝ) (E : Finset L) : ℝ :=
  ∑ X ∈ E, ∑ Y ∈ Eᶜ, (G X Y - α * B X Y)

open scoped Classical in
/-- `main:wqmc-graph`: a quartet tree `A, B | C, D` of weight `1` (and every other of weight `0`)
adds `1` to the bad edges `(A, B)`, `(C, D)` and to the four good edges `(A, C)`, `(A, D)`,
`(B, C)`, `(B, D)`, and nothing to the other edges. -/
theorem badEdge_goodEdge_single {A B C D : L} (h4 : ({A, B, C, D} : Finset L).card = 4) (X Y : L) :
    badEdge (fun q => if q = quartetTree A B C D h4 then 1 else 0) X Y =
        (if ({X, Y} : Finset L) = {A, B} ∨ ({X, Y} : Finset L) = {C, D} then 1 else 0) ∧
      goodEdge (fun q => if q = quartetTree A B C D h4 then 1 else 0) X Y =
        (if (X ∈ ({A, B} : Finset L) ∧ Y ∈ ({C, D} : Finset L)) ∨
            (X ∈ ({C, D} : Finset L) ∧ Y ∈ ({A, B} : Finset L)) then 1 else 0) := by
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := ne_of_card_four h4
  constructor
  · unfold badEdge
    rw [Finset.sum_eq_single (quartetTree A B C D h4) (fun q _ hq => by simp [hq])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · unfold goodEdge
    rw [Finset.sum_eq_single (quartetTree A B C D h4) (fun q _ hq => by simp [hq])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true, Separated, quartetTree_taxa, quartetTree_val]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    grind

/-- `main:three-quartets`: "It is easy to see that there are three possible quartet trees given by
their one nontrivial bipartition". -/
theorem main_three_quartets [Fintype L] {q : Finset L} (hq : q.card = 4) : (treesOn q).card = 3 :=
  card_treesOn hq

end Graph

/-! ### The weights of quartets on labels, from gene trees -/

variable (ℓ : Labelling S L)

/-- **Eq. 1** (`eq:1`), for one gene tree `t`: `f₀(M, N | O, P) = ∑_{m ∈ M} ∑_{n ∈ N} ∑_{o ∈ O} ∑_{p ∈ P}
w_T(m, n | o, p)`, the number of quartets `m, n | o, p` displayed by `t` with `m, n, o, p`
labelled `M, N, O, P`. For a set of gene trees, `w_T` counts the gene trees that display the
quartet, and the weight is the sum of these over the gene trees. -/
def f0 (t : GeneTree S) (M N O P : L) : ℝ :=
  ∑ m ∈ t.leafSet with ℓ.label m = M, ∑ n ∈ t.leafSet with ℓ.label n = N,
    ∑ o ∈ t.leafSet with ℓ.label o = O, ∑ p ∈ t.leafSet with ℓ.label p = P,
      if t.Displays m n o p then 1 else 0

/-- `|M|`: the number of species labelled `M`. -/
def labelCard [Fintype S] (M : L) : ℕ := (univ.filter fun m => ℓ.label m = M).card

/-- **Eq. 2** (`eq:2`), uniform normalization: `f₁(M, N | O, P) = f₀(M, N | O, P) / (|M| |N| |O| |P|)`. -/
def f1 [Fintype S] (t : GeneTree S) (M N O P : L) : ℝ :=
  f0 ℓ t M N O P / (labelCard ℓ M * labelCard ℓ N * labelCard ℓ O * labelCard ℓ P)

/-- **Eq. 3** (`eq:3`): `f(M, N | O, P) = ∑_{m ∈ M, n ∈ N, o ∈ O, p ∈ P} I(m, n, o, p) w_T(m, n | o, p)`, with
`I(m, n, o, p) = I(m) I(n) I(o) I(p)`. -/
def f (t : GeneTree S) (M N O P : L) : ℝ :=
  ∑ m ∈ t.leafSet with ℓ.label m = M, ∑ n ∈ t.leafSet with ℓ.label n = N,
    ∑ o ∈ t.leafSet with ℓ.label o = O, ∑ p ∈ t.leafSet with ℓ.label p = P,
      ℓ.imp m * ℓ.imp n * ℓ.imp o * ℓ.imp p * if t.Displays m n o p then 1 else 0

/-- The weight of the quartet tree `q` on labels from the gene trees `ts`: Eq. 3 summed over the
gene trees, for any way of writing `q` as `M, N | O, P` (`quartetWeight_eq`). Each displayed
quartet on leaves is counted in its eight orders, hence the division by 8. -/
def quartetWeight {k : ℕ} (ts : Fin k → GeneTree S) (q : QuartetTree L) : ℝ :=
  (∑ i, ∑ m ∈ (ts i).leafSet, ∑ n ∈ (ts i).leafSet, ∑ o ∈ (ts i).leafSet, ∑ p ∈ (ts i).leafSet,
    if ({{ℓ.label m, ℓ.label n}, {ℓ.label o, ℓ.label p}} : Finset (Finset L)) = q.val ∧
        (ts i).Displays m n o p
      then ℓ.imp m * ℓ.imp n * ℓ.imp o * ℓ.imp p else 0) / 8

/-! The weights of the quartet graph, Eq. 3 and the entries `B[X, Y]`, `G[X, Y]` all sum the weight
`I(m) I(n) I(o) I(p)` of the quartets `m, n | o, p` displayed by a gene tree against a function of
the labels of `m, n, o, p` (`qg_Phi`). The symmetries of `Displays` let this function be read in
any of the eight orders of `m, n | o, p` that keep the two pairs. -/

/-- The weight `I(m) I(n) I(o) I(p)` of the quartet `m, n | o, p` if the gene tree displays it. -/
private def qg_G (t : GeneTree S) (m n o p : S) : ℝ :=
  if t.Displays m n o p then ℓ.imp m * ℓ.imp n * ℓ.imp o * ℓ.imp p else 0

/-- The total weight of the quartets `m, n | o, p` displayed by `t`, each counted `φ(M, N, O, P)`
times, for the labels `M, N, O, P` of `m, n, o, p`. -/
private def qg_Phi (t : GeneTree S) (φ : L → L → L → L → ℝ) : ℝ :=
  ∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ o ∈ t.leafSet, ∑ p ∈ t.leafSet,
    φ (ℓ.label m) (ℓ.label n) (ℓ.label o) (ℓ.label p) * qg_G ℓ t m n o p

omit [DecidableEq L] in
private lemma qg_G_swap_left (t : GeneTree S) (m n o p : S) :
    qg_G ℓ t m n o p = qg_G ℓ t n m o p := by
  unfold qg_G
  by_cases h : t.Displays m n o p
  · simp only [h, GeneTree.displays_swap_left.1 h, ite_true]
    ring
  · simp only [h, mt GeneTree.displays_swap_left.2 h, ite_false]

omit [DecidableEq L] in
private lemma qg_G_swap_right (t : GeneTree S) (m n o p : S) :
    qg_G ℓ t m n o p = qg_G ℓ t m n p o := by
  unfold qg_G
  by_cases h : t.Displays m n o p
  · simp only [h, GeneTree.displays_swap_right.1 h, ite_true]
    ring
  · simp only [h, mt GeneTree.displays_swap_right.2 h, ite_false]

omit [DecidableEq L] in
private lemma qg_G_swap (t : GeneTree S) (m n o p : S) :
    qg_G ℓ t m n o p = qg_G ℓ t o p m n := by
  unfold qg_G
  by_cases h : t.Displays m n o p
  · simp only [h, GeneTree.displays_swap.1 h, ite_true]
    ring
  · simp only [h, mt GeneTree.displays_swap.2 h, ite_false]

omit [DecidableEq S] in
/-- The sums over `m, n` and over `o, p` commute. -/
private lemma qg_sum_comm_pairs (s : Finset S) (g : S → S → S → S → ℝ) :
    ∑ m ∈ s, ∑ n ∈ s, ∑ o ∈ s, ∑ p ∈ s, g m n o p =
      ∑ o ∈ s, ∑ p ∈ s, ∑ m ∈ s, ∑ n ∈ s, g m n o p :=
  calc _ = ∑ m ∈ s, ∑ o ∈ s, ∑ n ∈ s, ∑ p ∈ s, g m n o p :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m ∈ s, ∑ o ∈ s, ∑ p ∈ s, ∑ n ∈ s, g m n o p :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ o ∈ s, ∑ m ∈ s, ∑ p ∈ s, ∑ n ∈ s, g m n o p := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq L] in
private lemma qg_Phi_left (t : GeneTree S) (φ : L → L → L → L → ℝ) :
    qg_Phi ℓ t (fun a b c d => φ b a c d) = qg_Phi ℓ t φ := by
  unfold qg_Phi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ => ?_
  rw [qg_G_swap_left ℓ t n m o p]

omit [DecidableEq L] in
private lemma qg_Phi_right (t : GeneTree S) (φ : L → L → L → L → ℝ) :
    qg_Phi ℓ t (fun a b c d => φ a b d c) = qg_Phi ℓ t φ := by
  unfold qg_Phi
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ => ?_
  rw [qg_G_swap_right ℓ t m n p o]

omit [DecidableEq L] in
private lemma qg_Phi_pairs (t : GeneTree S) (φ : L → L → L → L → ℝ) :
    qg_Phi ℓ t (fun a b c d => φ c d a b) = qg_Phi ℓ t φ := by
  unfold qg_Phi
  rw [qg_sum_comm_pairs]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ => ?_
  rw [qg_G_swap ℓ t o p m n]

omit [DecidableEq L] in
private lemma qg_Phi_add (t : GeneTree S) (φ ψ : L → L → L → L → ℝ) :
    qg_Phi ℓ t (fun a b c d => φ a b c d + ψ a b c d) = qg_Phi ℓ t φ + qg_Phi ℓ t ψ := by
  unfold qg_Phi
  simp only [add_mul, Finset.sum_add_distrib]

omit [DecidableEq L] in
/-- A function of the labels read in the eight orders of `m, n | o, p` that keep the two pairs
counts each displayed quartet eight times as often. -/
private lemma qg_Phi_orbit8 (t : GeneTree S) (φ : L → L → L → L → ℝ) :
    qg_Phi ℓ t (fun a b c d => φ a b c d + φ b a c d + φ a b d c + φ b a d c + φ c d a b +
      φ d c a b + φ c d b a + φ d c b a) = 8 * qg_Phi ℓ t φ := by
  simp only [qg_Phi_add]
  have e1 := qg_Phi_left ℓ t φ
  have e2 := qg_Phi_right ℓ t φ
  have e3 : qg_Phi ℓ t (fun a b c d => φ b a d c) = qg_Phi ℓ t φ :=
    (qg_Phi_right ℓ t fun a b c d => φ b a c d).trans e1
  have e4 := qg_Phi_pairs ℓ t φ
  have e5 : qg_Phi ℓ t (fun a b c d => φ d c a b) = qg_Phi ℓ t φ :=
    (qg_Phi_pairs ℓ t fun a b c d => φ b a c d).trans e1
  have e6 : qg_Phi ℓ t (fun a b c d => φ c d b a) = qg_Phi ℓ t φ :=
    (qg_Phi_pairs ℓ t fun a b c d => φ a b d c).trans e2
  have e7 : qg_Phi ℓ t (fun a b c d => φ d c b a) = qg_Phi ℓ t φ :=
    (qg_Phi_pairs ℓ t fun a b c d => φ b a d c).trans e3
  rw [e1, e2, e3, e4, e5, e6, e7]
  ring

omit [DecidableEq L] in
/-- The same with the four orders that keep the pair `m, n` in front or put it behind. -/
private lemma qg_Phi_orbit4 (t : GeneTree S) (φ : L → L → L → L → ℝ) :
    qg_Phi ℓ t (fun a b c d => φ a b c d + φ b a c d + φ c d a b + φ d c a b) =
      4 * qg_Phi ℓ t φ := by
  simp only [qg_Phi_add]
  have e1 := qg_Phi_left ℓ t φ
  have e4 := qg_Phi_pairs ℓ t φ
  have e5 : qg_Phi ℓ t (fun a b c d => φ d c a b) = qg_Phi ℓ t φ :=
    (qg_Phi_pairs ℓ t fun a b c d => φ b a c d).trans e1
  rw [e1, e4, e5]
  ring

omit [DecidableEq S] in
private lemma qg_sum_filter4 (s : Finset S) (P₁ P₂ P₃ P₄ : S → Prop) [DecidablePred P₁]
    [DecidablePred P₂] [DecidablePred P₃] [DecidablePred P₄] (g : S → S → S → S → ℝ) :
    ∑ m ∈ s with P₁ m, ∑ n ∈ s with P₂ n, ∑ o ∈ s with P₃ o, ∑ p ∈ s with P₄ p, g m n o p =
      ∑ m ∈ s, ∑ n ∈ s, ∑ o ∈ s, ∑ p ∈ s,
        if P₁ m ∧ P₂ n ∧ P₃ o ∧ P₄ p then g m n o p else 0 := by
  simp only [Finset.sum_filter, Finset.ite_sum_zero, ite_and]

/-- The indicator of `(a, b, c, d) = (M, N, O, P)`. -/
private def qg_ind4 (M N O P a b c d : L) : ℝ :=
  if a = M ∧ b = N ∧ c = O ∧ d = P then 1 else 0

/-- Eq. 3 as a total weight of displayed quartets. -/
private lemma qg_f_eq_Phi (t : GeneTree S) (M N O P : L) :
    f ℓ t M N O P = qg_Phi ℓ t (qg_ind4 M N O P) := by
  unfold f qg_Phi qg_G qg_ind4
  rw [qg_sum_filter4]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-- The weight of a quartet tree on labels as a total weight of displayed quartets. -/
private lemma qg_quartetWeight_eq_Phi {k : ℕ} (ts : Fin k → GeneTree S) (q : QuartetTree L) :
    quartetWeight ℓ ts q = (∑ i, qg_Phi ℓ (ts i) fun a b c d =>
      if ({{a, b}, {c, d}} : Finset (Finset L)) = q.val then 1 else 0) / 8 := by
  unfold quartetWeight qg_Phi qg_G
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun o _ =>
      Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all

/-- The pairs `{a, b}, {c, d}` are `{M, N}, {O, P}` for exactly one of the eight orders of
`M, N | O, P` that keep the two pairs. -/
private lemma qg_pairs_eq_ind {M N O P : L} (hMN : M ≠ N) (hMO : M ≠ O) (hMP : M ≠ P)
    (hNO : N ≠ O) (hNP : N ≠ P) (hOP : O ≠ P) (a b c d : L) :
    (if ({{a, b}, {c, d}} : Finset (Finset L)) = {{M, N}, {O, P}} then (1 : ℝ) else 0) =
      qg_ind4 M N O P a b c d + qg_ind4 M N O P b a c d + qg_ind4 M N O P a b d c +
        qg_ind4 M N O P b a d c + qg_ind4 M N O P c d a b + qg_ind4 M N O P d c a b +
        qg_ind4 M N O P c d b a + qg_ind4 M N O P d c b a := by
  simp only [qg_pair_eq_pair_iff, qg_ind4]
  grind

/-- The weight of a quartet tree on labels is `f(M, N | O, P)` summed over the gene trees, for any
way of writing it as `M, N | O, P`. -/
theorem quartetWeight_eq {k : ℕ} (ts : Fin k → GeneTree S) (hts : ∀ i, (ts i).leaves.Nodup)
    {q : QuartetTree L} {M N O P : L} (hq : q.val = {{M, N}, {O, P}}) :
    quartetWeight ℓ ts q = ∑ i, f ℓ (ts i) M N O P := by
  -- distinct leaf labels are not needed: the symmetries of `Displays` hold in every gene tree
  have _ := hts
  obtain ⟨hMN, hMO, hMP, hNO, hNP, hOP⟩ := qg_isQuartetTree_iff.1 (hq ▸ q.property)
  rw [qg_quartetWeight_eq_Phi, hq]
  have key : ∀ i, qg_Phi ℓ (ts i) (fun a b c d =>
      if ({{a, b}, {c, d}} : Finset (Finset L)) = {{M, N}, {O, P}} then 1 else 0) =
        8 * f ℓ (ts i) M N O P := by
    intro i
    rw [qg_f_eq_Phi, ← qg_Phi_orbit8]
    congr 1
    funext a b c d
    exact qg_pairs_eq_ind hMN hMO hMP hNO hNP hOP a b c d
  simp only [key, ← Finset.mul_sum]
  ring

/-! ### The edges of the quartet graph, from a gene tree -/

/-- **`B[X, Y]`** for the gene tree `t` (`eq:13`, Eq. 13; the first line of the proof of Lemma 5): the
total weight `I(m) I(n) I(z) I(w)` of the quartets `m, n | z, w` displayed by `t` with `m`
labelled `X`, `n` labelled `Y`, and `z, w` labelled by two distinct labels other than `X, Y`: those
in which `X, Y` are siblings. The pairs `{z, w}` are unordered: the double sum counts each twice. -/
def bad (t : GeneTree S) (X Y : L) : ℝ :=
  (∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
    if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
        ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ t.Displays m n z w
      then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0) / 2

/-- **`G[X, Y]`** for the gene tree `t`: the same total weight over the quartets on `m, n, z, w`
in which `X, Y` are not siblings, `m, z | n, w` or `m, w | n, z`. -/
def good (t : GeneTree S) (X Y : L) : ℝ :=
  (∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
    if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
        ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧
        (t.Displays m z n w ∨ t.Displays m w n z)
      then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0) / 2

/-- `supp:eq:3` (first part): `B[X, Y] = B[Y, X]`. -/
theorem bad_comm (t : GeneTree S) (X Y : L) : bad ℓ t X Y = bad ℓ t Y X := by
  unfold bad
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  refine if_congr ?_ (by ring) rfl
  rw [GeneTree.displays_swap_left (a := m)]
  tauto

/-- A quartet tree on the labels has the cherries `{a, b}, {c, d}` only if `a, b, c, d` are
distinct, and then there is exactly one. -/
private lemma qg_sum_q_ind [Fintype L] (C : Finset (Finset L) → Prop) [DecidablePred C]
    (a b c d : L) :
    ∑ q : QuartetTree L,
        (if C q.val ∧ ({{a, b}, {c, d}} : Finset (Finset L)) = q.val then (1 : ℝ) else 0) =
      if (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧ C {{a, b}, {c, d}} then 1 else 0 := by
  by_cases hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  · rw [Finset.sum_eq_single ⟨{{a, b}, {c, d}}, qg_isQuartetTree_iff.2 hd⟩]
    · simp [hd]
    · intro q _ hq
      refine ite_eq_right ?_
      rintro ⟨-, h⟩
      exact hq (Subtype.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right fun h => hd h.1]
    refine Finset.sum_eq_zero fun q _ => ite_eq_right ?_
    rintro ⟨-, h⟩
    exact hd (qg_isQuartetTree_iff.1 (h ▸ q.property))

/-- The total weight of the quartet trees on labels whose cherries satisfy `C`, from the gene
trees: each displayed quartet on leaves counts once for each of its eight orders. -/
private lemma qg_sum_quartetWeight [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S)
    (C : Finset (Finset L) → Prop) [DecidablePred C] :
    ∑ q : QuartetTree L, (if C q.val then quartetWeight ℓ ts q else 0) =
      (∑ i, qg_Phi ℓ (ts i) fun a b c d =>
        if (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧ C {{a, b}, {c, d}} then 1 else 0) /
        8 := by
  simp only [qg_quartetWeight_eq_Phi, qg_Phi, ← qg_sum_q_ind, div_eq_mul_inv, Finset.sum_mul]
  have hq : ∀ q : QuartetTree L, (if C q.val then ∑ i, ∑ m ∈ (ts i).leafSet,
      ∑ n ∈ (ts i).leafSet, ∑ o ∈ (ts i).leafSet, ∑ p ∈ (ts i).leafSet,
        (if ({{ℓ.label m, ℓ.label n}, {ℓ.label o, ℓ.label p}} : Finset (Finset L)) = q.val
          then (1 : ℝ) else 0) * qg_G ℓ (ts i) m n o p * 8⁻¹ else 0) =
      ∑ i, ∑ m ∈ (ts i).leafSet, ∑ n ∈ (ts i).leafSet, ∑ o ∈ (ts i).leafSet,
        ∑ p ∈ (ts i).leafSet,
          (if C q.val ∧ ({{ℓ.label m, ℓ.label n}, {ℓ.label o, ℓ.label p}} : Finset (Finset L)) =
            q.val then (1 : ℝ) else 0) * qg_G ℓ (ts i) m n o p * 8⁻¹ := by
    intro q
    by_cases hC : C q.val <;> simp [hC]
  simp only [hq]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun o _ => ?_)
  exact Finset.sum_comm

/-- The indicator of the quartets `X, Y | Z, W` with `Z, W` distinct labels other than `X, Y`, those
that `B[X, Y]` counts. -/
private def qg_beta (X Y a b c d : L) : ℝ :=
  if a = X ∧ b = Y ∧ c ≠ d ∧ c ≠ X ∧ c ≠ Y ∧ d ≠ X ∧ d ≠ Y then 1 else 0

/-- The indicator of the quartets `X, Z | Y, W` with `Z, W` distinct labels other than `X, Y`, those
that `G[X, Y]` counts. -/
private def qg_gamma (X Y a b c d : L) : ℝ :=
  if a = X ∧ c = Y ∧ b ≠ d ∧ b ≠ X ∧ b ≠ Y ∧ d ≠ X ∧ d ≠ Y then 1 else 0

private lemma qg_bad_eq_Phi (t : GeneTree S) (X Y : L) :
    bad ℓ t X Y = qg_Phi ℓ t (qg_beta X Y) / 2 := by
  unfold bad qg_Phi qg_G qg_beta
  congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hD : t.Displays m n z w <;> simp [hD]

private lemma qg_good_eq_Phi {t : GeneTree S} (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    good ℓ t X Y = qg_Phi ℓ t (qg_gamma X Y) := by
  -- `X, Y` are in different cherries of `m, z | n, w` or of `m, w | n, z`, not both
  have h1 : qg_Phi ℓ t (qg_gamma X Y) =
      ∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
        qg_gamma X Y (ℓ.label m) (ℓ.label z) (ℓ.label n) (ℓ.label w) * qg_G ℓ t m z n w := by
    unfold qg_Phi
    exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
  have h2 : qg_Phi ℓ t (qg_gamma X Y) =
      ∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
        qg_gamma X Y (ℓ.label m) (ℓ.label w) (ℓ.label n) (ℓ.label z) * qg_G ℓ t m w n z := by
    unfold qg_Phi
    exact Finset.sum_congr rfl fun m _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ => Finset.sum_comm)
  have key : good ℓ t X Y * 2 =
      (∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
        qg_gamma X Y (ℓ.label m) (ℓ.label z) (ℓ.label n) (ℓ.label w) * qg_G ℓ t m z n w) +
      ∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
        qg_gamma X Y (ℓ.label m) (ℓ.label w) (ℓ.label n) (ℓ.label z) * qg_G ℓ t m w n z := by
    rw [← Finset.sum_add_distrib]
    unfold good
    rw [div_mul_cancel₀ _ two_ne_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold qg_gamma qg_G
    by_cases hc : ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
        ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y
    · obtain ⟨hm, hn, hzw, hzX, hzY, hwX, hwY⟩ := hc
      have hc' : ℓ.label w ≠ ℓ.label z := Ne.symm hzw
      by_cases d1 : t.Displays m z n w
      · -- the leaves are distinct, so `t` does not also display `m, w | n, z`
        have d2 : ¬ t.Displays m w n z := by
          intro d2
          obtain ⟨lm, lz, ln, lw⟩ := GeneTree.mem_leaves_of_displays d1
          have hmz : m ≠ z := by rintro rfl; exact hzX hm
          have hmn : m ≠ n := by rintro rfl; exact hXY (hm.symm.trans hn)
          have hmw : m ≠ w := by rintro rfl; exact hwX hm
          have hzn : z ≠ n := by rintro rfl; exact hzY hn
          have hzw' : z ≠ w := by rintro rfl; exact hzw rfl
          have hnw : n ≠ w := by rintro rfl; exact hwY hn
          exact (GeneTree.displays_trichotomy ht lm lz ln lw
            (qg_card_four hmz hmn hmw hzn hzw' hnw)).2.2.1
            ⟨d1, GeneTree.displays_swap_right.1 d2⟩
        simp only [hm, hn, hzw, hzX, hzY, hwX, hwY, hc', d1, d2, ne_eq, not_false_eq_true,
          and_self, or_false, ite_true, ite_false, mul_zero, add_zero]
        ring
      · by_cases d2 : t.Displays m w n z
        · simp [hm, hn, hzw, hzX, hzY, hwX, hwY, hc', d1, d2]
          ring
        · simp [hm, hn, hzw, hzX, hzY, hwX, hwY, hc', d1, d2]
    · have hc' : ¬ (ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label w ≠ ℓ.label z ∧ ℓ.label w ≠ X ∧
          ℓ.label w ≠ Y ∧ ℓ.label z ≠ X ∧ ℓ.label z ≠ Y) :=
        fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ => hc ⟨a1, a2, Ne.symm a3, a6, a7, a4, a5⟩
      rw [ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1⟩]
      simp only [hc, hc', ite_false, zero_mul, add_zero]
  rw [← h1, ← h2] at key
  linarith

/-- On four labels, the quartet trees in which `X, Y` form a cherry are those of the four orders
of `X, Y | Z, W` with `Z, W` distinct labels other than `X, Y`. -/
private lemma qg_bad_ind {X Y : L} (hXY : X ≠ Y) (a b c d : L) :
    (if (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        ({X, Y} : Finset L) ∈ ({{a, b}, {c, d}} : Finset (Finset L)) then (1 : ℝ) else 0) =
      qg_beta X Y a b c d + qg_beta X Y b a c d + qg_beta X Y c d a b + qg_beta X Y d c a b := by
  simp only [Finset.mem_insert, Finset.mem_singleton, qg_pair_eq_pair_iff, qg_beta]
  grind

/-- On four labels, the quartet trees in which `X, Y` are in different cherries are those of the
eight orders of `X, Z | Y, W` with `Z, W` distinct labels other than `X, Y`. -/
private lemma qg_good_ind {X Y : L} (hXY : X ≠ Y) (a b c d : L) :
    (if (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        (X ∈ ({{a, b}, {c, d}} : Finset (Finset L)).sup id ∧
          Y ∈ ({{a, b}, {c, d}} : Finset (Finset L)).sup id ∧
          ∀ B ∈ ({{a, b}, {c, d}} : Finset (Finset L)), ¬ (X ∈ B ∧ Y ∈ B)) then (1 : ℝ) else 0) =
      qg_gamma X Y a b c d + qg_gamma X Y b a c d + qg_gamma X Y a b d c +
        qg_gamma X Y b a d c + qg_gamma X Y c d a b + qg_gamma X Y d c a b +
        qg_gamma X Y c d b a + qg_gamma X Y d c b a := by
  simp only [Finset.sup_insert, Finset.sup_singleton, id, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, qg_gamma]
  grind

/-- **The quartet graph from the gene trees** (`main:direct`). Summed over the gene trees,
TREE-QMC's `B[X, Y]` is the bad edge of wQMC's quartet graph for the quartet weights of Eq. 3:
"we provide an algorithm to build the (normalized) quartet graph directly from the input gene
trees". -/
theorem badEdge_quartetWeight [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S)
    (hts : ∀ i, (ts i).leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    badEdge (quartetWeight ℓ ts) X Y = ∑ i, bad ℓ (ts i) X Y := by
  -- distinct leaf labels are not needed: the symmetries of `Displays` hold in every gene tree
  have _ := hts
  have h := qg_sum_quartetWeight ℓ ts fun P => ({X, Y} : Finset L) ∈ P
  unfold badEdge
  rw [h]
  have e : ∀ i, qg_Phi ℓ (ts i) (fun a b c d =>
      if (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        ({X, Y} : Finset L) ∈ ({{a, b}, {c, d}} : Finset (Finset L)) then 1 else 0) =
      4 * qg_Phi ℓ (ts i) (qg_beta X Y) := by
    intro i
    rw [← qg_Phi_orbit4]
    congr 1
    funext a b c d
    exact qg_bad_ind hXY a b c d
  simp only [e, qg_bad_eq_Phi, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **The quartet graph from the gene trees** (`main:direct`), for the good edges. -/
theorem goodEdge_quartetWeight [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S)
    (hts : ∀ i, (ts i).leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    goodEdge (quartetWeight ℓ ts) X Y = ∑ i, good ℓ (ts i) X Y := by
  have h := qg_sum_quartetWeight ℓ ts fun P =>
    X ∈ P.sup id ∧ Y ∈ P.sup id ∧ ∀ B ∈ P, ¬ (X ∈ B ∧ Y ∈ B)
  unfold goodEdge
  refine ((Finset.sum_congr rfl fun q _ => ?_).trans h).trans ?_
  · congr 1
  have e : ∀ i, qg_Phi ℓ (ts i) (fun a b c d =>
      if (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        (X ∈ ({{a, b}, {c, d}} : Finset (Finset L)).sup id ∧
          Y ∈ ({{a, b}, {c, d}} : Finset (Finset L)).sup id ∧
          ∀ B ∈ ({{a, b}, {c, d}} : Finset (Finset L)), ¬ (X ∈ B ∧ Y ∈ B)) then 1 else 0) =
      8 * qg_Phi ℓ (ts i) (qg_gamma X Y) := by
    intro i
    rw [← qg_Phi_orbit8]
    congr 1
    funext a b c d
    convert qg_good_ind hXY a b c d using 2
  simp only [e, qg_good_eq_Phi ℓ (hts _) hXY, ← Finset.mul_sum]
  ring

/-! ### Normalization -/

/-- On four distinct labels, the leaves of a gene tree with distinct leaf labels that carry them are
four distinct leaves, and the gene tree displays exactly one of the three quartets on them: the
three values of Eq. 3 add up to the total importance `∑ I(m) I(n) I(o) I(p)` of these quartets. -/
private lemma qg_f_three {t : GeneTree S} (ht : t.leaves.Nodup) {M N O P : L}
    (h4 : ({M, N, O, P} : Finset L).card = 4) :
    f ℓ t M N O P + f ℓ t M O N P + f ℓ t M P N O =
      ∑ m ∈ t.leafSet with ℓ.label m = M, ∑ n ∈ t.leafSet with ℓ.label n = N,
        ∑ o ∈ t.leafSet with ℓ.label o = O, ∑ p ∈ t.leafSet with ℓ.label p = P,
          ℓ.imp m * ℓ.imp n * ℓ.imp o * ℓ.imp p := by
  obtain ⟨hMN, hMO, hMP, hNO, hNP, hOP⟩ := ne_of_card_four h4
  have h2 : f ℓ t M O N P =
      ∑ m ∈ t.leafSet with ℓ.label m = M, ∑ n ∈ t.leafSet with ℓ.label n = N,
        ∑ o ∈ t.leafSet with ℓ.label o = O, ∑ p ∈ t.leafSet with ℓ.label p = P,
          ℓ.imp m * ℓ.imp o * ℓ.imp n * ℓ.imp p * (if t.Displays m o n p then 1 else 0) :=
    Finset.sum_congr rfl fun m _ => Finset.sum_comm
  have h3 : f ℓ t M P N O =
      ∑ m ∈ t.leafSet with ℓ.label m = M, ∑ n ∈ t.leafSet with ℓ.label n = N,
        ∑ o ∈ t.leafSet with ℓ.label o = O, ∑ p ∈ t.leafSet with ℓ.label p = P,
          ℓ.imp m * ℓ.imp p * ℓ.imp n * ℓ.imp o * (if t.Displays m p n o then 1 else 0) :=
    Finset.sum_congr rfl fun m _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ => Finset.sum_comm)
  rw [h2, h3]
  unfold f
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn =>
    Finset.sum_congr rfl fun o ho => Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter, GeneTree.mem_leafSet] at hm hn ho hp
  have hmn : m ≠ n := by rintro rfl; exact hMN (hm.2.symm.trans hn.2)
  have hmo : m ≠ o := by rintro rfl; exact hMO (hm.2.symm.trans ho.2)
  have hmp : m ≠ p := by rintro rfl; exact hMP (hm.2.symm.trans hp.2)
  have hno : n ≠ o := by rintro rfl; exact hNO (hn.2.symm.trans ho.2)
  have hnp : n ≠ p := by rintro rfl; exact hNP (hn.2.symm.trans hp.2)
  have hop : o ≠ p := by rintro rfl; exact hOP (ho.2.symm.trans hp.2)
  obtain ⟨hor, n12, n13, n23⟩ := GeneTree.displays_trichotomy ht hm.1 hn.1 ho.1 hp.1
    (qg_card_four hmn hmo hmp hno hnp hop)
  rcases hor with d1 | d2 | d3
  · have d2 : ¬ t.Displays m o n p := fun h => n12 ⟨d1, h⟩
    have d3 : ¬ t.Displays m p n o := fun h => n13 ⟨d1, h⟩
    simp only [d1, d2, d3, ite_true, ite_false]
    ring
  · have d1 : ¬ t.Displays m n o p := fun h => n12 ⟨h, d2⟩
    have d3 : ¬ t.Displays m p n o := fun h => n23 ⟨d2, h⟩
    simp only [d1, d2, d3, ite_true, ite_false]
    ring
  · have d1 : ¬ t.Displays m n o p := fun h => n13 ⟨h, d3⟩
    have d2 : ¬ t.Displays m o n p := fun h => n23 ⟨h, d3⟩
    simp only [d1, d2, d3, ite_true, ite_false]
    ring

/-- `main:votes-singletons`: "When labels `M, N, O, P` are all singletons, each gene tree casts
exactly one vote for one of the three possible quartets" (no missing data: their species are
leaves of the binary gene tree). -/
theorem main_votes_singletons {t : GeneTree S} (ht : t.leaves.Nodup) {m n o p : S}
    (hm : m ∈ t.leaves) (hn : n ∈ t.leaves) (ho : o ∈ t.leaves) (hp : p ∈ t.leaves)
    (hℓ : ∀ x ∈ ({m, n, o, p} : Finset S), ∀ y, ℓ.label y = ℓ.label x → y = x)
    (h4 : ({ℓ.label m, ℓ.label n, ℓ.label o, ℓ.label p} : Finset L).card = 4) :
    let M := ℓ.label m; let N := ℓ.label n; let O := ℓ.label o; let P := ℓ.label p
    f0 ℓ t M N O P + f0 ℓ t M O N P + f0 ℓ t M P N O = 1 ∧
      (f0 ℓ t M N O P = 0 ∨ f0 ℓ t M N O P = 1) ∧ (f0 ℓ t M O N P = 0 ∨ f0 ℓ t M O N P = 1) ∧
      (f0 ℓ t M P N O = 0 ∨ f0 ℓ t M P N O = 1) := by
  dsimp only
  obtain ⟨hMN, hMO, hMP, hNO, hNP, hOP⟩ := ne_of_card_four h4
  -- a singleton labels one species, here a leaf of the gene tree
  have hfil : ∀ a ∈ ({m, n, o, p} : Finset S), a ∈ t.leaves →
      (t.leafSet.filter fun y => ℓ.label y = ℓ.label a) = {a} := by
    intro a ha hal
    ext y
    simp only [Finset.mem_filter, GeneTree.mem_leafSet, Finset.mem_singleton]
    refine ⟨fun h => hℓ a ha y h.2, ?_⟩
    rintro rfl
    exact ⟨hal, rfl⟩
  unfold f0
  rw [hfil m (by simp) hm, hfil n (by simp) hn, hfil o (by simp) ho, hfil p (by simp) hp]
  simp only [Finset.sum_singleton]
  have hmn : m ≠ n := by rintro rfl; exact hMN rfl
  have hmo : m ≠ o := by rintro rfl; exact hMO rfl
  have hmp : m ≠ p := by rintro rfl; exact hMP rfl
  have hno : n ≠ o := by rintro rfl; exact hNO rfl
  have hnp : n ≠ p := by rintro rfl; exact hNP rfl
  have hop : o ≠ p := by rintro rfl; exact hOP rfl
  obtain ⟨hor, n12, n13, n23⟩ := GeneTree.displays_trichotomy ht hm hn ho hp
    (qg_card_four hmn hmo hmp hno hnp hop)
  rcases hor with d1 | d2 | d3
  · have d2 : ¬ t.Displays m o n p := fun h => n12 ⟨d1, h⟩
    have d3 : ¬ t.Displays m p n o := fun h => n13 ⟨d1, h⟩
    simp [d1, d2, d3]
  · have d1 : ¬ t.Displays m n o p := fun h => n12 ⟨h, d2⟩
    have d3 : ¬ t.Displays m p n o := fun h => n23 ⟨d2, h⟩
    simp [d1, d2, d3]
  · have d1 : ¬ t.Displays m n o p := fun h => n13 ⟨h, d3⟩
    have d2 : ¬ t.Displays m o n p := fun h => n23 ⟨h, d3⟩
    simp [d1, d2, d3]

/-- `main:votes-artificial`: "Otherwise, each gene tree casts `|M| · |N| · |O| · |P|` votes"
(no missing data: every species is a leaf of the binary gene tree). -/
theorem main_votes_artificial [Fintype S] {t : GeneTree S} (ht : t.leaves.Nodup)
    (hu : t.leafSet = univ) {M N O P : L} (h4 : ({M, N, O, P} : Finset L).card = 4) :
    f0 ℓ t M N O P + f0 ℓ t M O N P + f0 ℓ t M P N O =
      labelCard ℓ M * labelCard ℓ N * labelCard ℓ O * labelCard ℓ P := by
  -- Eq. 1 is Eq. 3 with every importance value 1
  let ℓ' : Labelling S L := ⟨ℓ.label, ℓ.isArt, fun _ => 1⟩
  have e : ∀ M N O P : L, f0 ℓ t M N O P = f ℓ' t M N O P := fun M N O P => by
    simp [f, f0, ℓ']
  rw [e, e, e, qg_f_three ℓ' ht h4]
  simp only [ℓ', mul_one, Finset.sum_const, nsmul_eq_mul, hu, labelCard]
  ring

/-- `main:eq3-eq2`: "Equation 3 reduces to Equation 2 when `I(m) = |M|⁻¹` for all `m ∈ M`". -/
theorem main_eq3_eq2 [Fintype S] (hI : ∀ m, ℓ.imp m = (labelCard ℓ (ℓ.label m) : ℝ)⁻¹)
    (t : GeneTree S) (M N O P : L) : f ℓ t M N O P = f1 ℓ t M N O P := by
  unfold f f1 f0
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn =>
    Finset.sum_congr rfl fun o ho => Finset.sum_congr rfl fun p hp => ?_
  rw [hI m, hI n, hI o, hI p, (Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hn).2,
    (Finset.mem_filter.1 ho).2, (Finset.mem_filter.1 hp).2]
  ring

/-- `main:eq3-eq1`: "In the unnormalized (n0) case, we assign all species an importance value of 1
so that Equation 3 reduces to Equation 1". -/
theorem main_eq3_eq1 (hI : ∀ m, ℓ.imp m = 1) (t : GeneTree S) (M N O P : L) :
    f ℓ t M N O P = f0 ℓ t M N O P := by
  simp [f, f0, hI]

/-- **Eq. 4** (`eq:4`): "the quartet weights will be normalized whenever Equation 3
corresponds to a weighted average, meaning that `∑_{m ∈ M, n ∈ N, o ∈ O, p ∈ P} I(m, n, o, p) = 1`.
It is easy to see that this will be the case whenever `∑_{m ∈ M} I(m) = 1` (and similarly for `N,
O, P`)", for the species `s` (the leaves of a gene tree). -/
theorem equation4 (s : Finset S) {M N O P : L}
    (hM : ∑ m ∈ s with ℓ.label m = M, ℓ.imp m = 1) (hN : ∑ n ∈ s with ℓ.label n = N, ℓ.imp n = 1)
    (hO : ∑ o ∈ s with ℓ.label o = O, ℓ.imp o = 1) (hP : ∑ p ∈ s with ℓ.label p = P, ℓ.imp p = 1) :
    ∑ m ∈ s with ℓ.label m = M, ∑ n ∈ s with ℓ.label n = N, ∑ o ∈ s with ℓ.label o = O,
      ∑ p ∈ s with ℓ.label p = P, ℓ.imp m * ℓ.imp n * ℓ.imp o * ℓ.imp p = 1 := by
  simp only [← Finset.mul_sum, hM, hN, hO, hP, mul_one]

/-- `main:one-vote`: "With normalization, each gene tree gets one vote for each subset of four
labels, although this vote can be split across the three possible quartets". -/
theorem main_one_vote {t : GeneTree S} (ht : t.leaves.Nodup) {M N O P : L}
    (h4 : ({M, N, O, P} : Finset L).card = 4)
    (hnorm : ∀ D ∈ ({M, N, O, P} : Finset L), ∑ m ∈ t.leafSet with ℓ.label m = D, ℓ.imp m = 1) :
    f ℓ t M N O P + f ℓ t M O N P + f ℓ t M P N O = 1 := by
  rw [qg_f_three ℓ ht h4]
  exact equation4 ℓ t.leafSet (hnorm M (by simp)) (hnorm N (by simp)) (hnorm O (by simp))
    (hnorm P (by simp))

/-- `main:one-vote`, on the weights of the quartet graph: with every species a leaf of each binary
gene tree and the importance values of each label summing to 1, the three quartet trees on four
labels have weights summing to the number of gene trees. -/
theorem quartetWeight_treesOn [Fintype S] [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S)
    (hts : ∀ i, (ts i).leaves.Nodup ∧ (ts i).leafSet = univ) {q : Finset L} (hq : q.card = 4)
    (hnorm : ∀ D ∈ q, ∑ m with ℓ.label m = D, ℓ.imp m = 1) :
    ∑ r ∈ treesOn q, quartetWeight ℓ ts r = k := by
  -- write `q = {M, N, O, P}`; its quartet trees are `M, N | O, P`, `M, O | N, P`, `M, P | N, O`
  obtain ⟨M, hM⟩ := Finset.card_pos.1 (show 0 < q.card by omega)
  obtain ⟨N, O, P, hNO, hNP, hOP, he⟩ :=
    Finset.card_eq_three.1 (show (q.erase M).card = 3 by rw [Finset.card_erase_of_mem hM]; omega)
  have hq' : q = {M, N, O, P} := by rw [← he, Finset.insert_erase hM]
  have hMn : M ∉ ({N, O, P} : Finset L) := by rw [← he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hMn
  obtain ⟨hMN, hMO, hMP⟩ := hMn
  have c1 := qg_card_four hMN hMO hMP hNO hNP hOP
  have c2 := qg_card_four hMO hMN hMP hNO.symm hOP hNP
  have c3 := qg_card_four hMP hMN hMO hNP.symm hOP.symm hNO
  have h12 : quartetTree M N O P c1 ≠ quartetTree M O N P c2 := fun h => by
    have := congrArg Subtype.val h
    simp only [quartetTree_val, qg_pair_eq_pair_iff] at this
    grind
  have h13 : quartetTree M N O P c1 ≠ quartetTree M P N O c3 := fun h => by
    have := congrArg Subtype.val h
    simp only [quartetTree_val, qg_pair_eq_pair_iff] at this
    grind
  have h23 : quartetTree M O N P c2 ≠ quartetTree M P N O c3 := fun h => by
    have := congrArg Subtype.val h
    simp only [quartetTree_val, qg_pair_eq_pair_iff] at this
    grind
  have htrees : treesOn q =
      {quartetTree M N O P c1, quartetTree M O N P c2, quartetTree M P N O c3} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [mem_treesOn, hq']
      rcases hr with rfl | rfl | rfl <;> rw [quartetTree_taxa] <;> ext x <;> simp <;> tauto
    · rw [card_treesOn hq, Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]
  rw [htrees, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
    quartetWeight_eq ℓ ts (fun i => (hts i).1) (quartetTree_val _ _ _ _ _),
    quartetWeight_eq ℓ ts (fun i => (hts i).1) (quartetTree_val _ _ _ _ _),
    quartetWeight_eq ℓ ts (fun i => (hts i).1) (quartetTree_val _ _ _ _ _),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  -- each gene tree casts one vote on `q`
  have hvote : ∀ i, f ℓ (ts i) M N O P + f ℓ (ts i) M O N P + f ℓ (ts i) M P N O = 1 := by
    intro i
    refine main_one_vote ℓ (hts i).1 c1 fun D hD => ?_
    rw [(hts i).2]
    exact hnorm D (hq' ▸ hD)
  calc _ = ∑ _i : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by rw [← hvote i]; ring
    _ = k := by simp

/-- `main:n2-normalizes`: "By construction, `∑_{z ∈ Z} I(z) = 1` so this approach normalizes the
quartet weights". With the importance values of Eq. 5, from a tree `T D` for each artificial taxon
`D` whose leaves are the species labelled `D`, and 1 for singletons, each binary gene tree with
every species casts one vote, split over the three quartet trees, on each set of four labels. -/
theorem main_n2_normalizes [Fintype S] (T : L → RTree S)
    (hT : ∀ D, ℓ.isArt D = true →
      (T D).WellFormed ∧ (T D).leaves.Nodup ∧ ∀ m, m ∈ (T D).leaves ↔ ℓ.label m = D)
    (hI : ∀ m, ℓ.imp m = if ℓ.isArt (ℓ.label m) then (T (ℓ.label m)).importance m else 1)
    (hsingle : ∀ m n, ℓ.isArt (ℓ.label m) = false → ℓ.label m = ℓ.label n → m = n)
    {t : GeneTree S} (ht : t.leaves.Nodup) (hu : t.leafSet = univ) {M N O P : L}
    (h4 : ({M, N, O, P} : Finset L).card = 4) (hlab : ∀ D ∈ ({M, N, O, P} : Finset L), ∃ m, ℓ.label m = D) :
    f ℓ t M N O P + f ℓ t M O N P + f ℓ t M P N O = 1 := by
  refine main_one_vote ℓ ht h4 fun D hD => ?_
  rw [hu]
  by_cases hart : ℓ.isArt D = true
  · -- an artificial taxon: the importance values of the leaves of `T D` sum to 1
    obtain ⟨hwf, hnd, hmem⟩ := hT D hart
    have hfil : (Finset.univ.filter fun m => ℓ.label m = D) = (T D).leaves.toFinset := by
      ext m
      simp [hmem]
    rw [hfil, Finset.sum_congr rfl (g := (T D).importance), List.sum_toFinset _ hnd,
      RTree.sum_importance hwf hnd]
    intro m hm
    rw [hI m, (hmem m).1 (List.mem_toFinset.1 hm)]
    simp [hart]
  · -- a singleton: one species, of importance 1
    obtain ⟨m₀, hm₀⟩ := hlab D hD
    have hart' : ℓ.isArt (ℓ.label m₀) = false := by rw [hm₀]; simpa using hart
    have hfil : (Finset.univ.filter fun m => ℓ.label m = D) = {m₀} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => (hsingle m₀ m hart' (hm₀.trans h.symm)).symm, ?_⟩
      rintro rfl
      exact hm₀
    rw [hfil, Finset.sum_singleton, hI m₀, hart']
    simp

/-! ### The subproblem of a bipartition -/

/-- The labels of the subproblem on the side `E` of a bipartition (Supplemental Materials, Section 1,
Fig. S1): a species of `E` is its own label, a singleton; the other species are labelled by the
artificial taxon `none`, which stands for them. Every importance value is 1 (no normalization). -/
def sideLabelling (E : Finset S) : Labelling S (Option E) :=
  ⟨fun x => if hx : x ∈ E then some ⟨x, hx⟩ else none, fun D => D.isNone, fun _ => 1⟩

/-- `supp:deferred`: "If the quartet is untouched or deferred, it is assigned to one of the two
subproblems ... To add a deferred quartet to `Q_{E+}`, its one leaf labeled by an element of `F` is
relabeled with artificial taxon `F`. After this relabeling process has been completed for all
deferred quartets, there can be multiples of the same quartet (each with its own weight). These
multiples are replaced by a single quartet whose weight is the sum." Relabelling the gene tree
instead ("updating the input data (either gene trees or weighted quartets) accordingly", Fig. S1)
gives the same weights without normalization: an untouched quartet on `E` keeps its weight, and a
deferred one, `A, B | C, F`, has the sum of the weights of the quartets `A, B | C, f` over the species
`f` outside `E`. -/
theorem supp_deferred (E : Finset S) (t : GeneTree S) {A B C D : S} (hA : A ∈ E) (hB : B ∈ E)
    (hC : C ∈ E) (hD : D ∈ E) :
    f0 (sideLabelling E) t (some ⟨A, hA⟩) (some ⟨B, hB⟩) (some ⟨C, hC⟩) (some ⟨D, hD⟩) =
        f0 (Labelling.trivial S) t A B C D ∧
      f0 (sideLabelling E) t (some ⟨A, hA⟩) (some ⟨B, hB⟩) (some ⟨C, hC⟩) none =
        ∑ x ∈ t.leafSet with x ∉ E, f0 (Labelling.trivial S) t A B C x := by
  -- the species labelled by the singleton `some ⟨x, hx⟩` is `x`, and those labelled `none` are
  -- the species outside `E`
  have hsome : ∀ {x : S} (hx : x ∈ E) (y : S),
      (sideLabelling E).label y = some ⟨x, hx⟩ ↔ (Labelling.trivial S).label y = x := by
    intro x hx y
    by_cases hy : y ∈ E
    · simp [sideLabelling, Labelling.trivial, hy]
    · simp only [sideLabelling, Labelling.trivial, hy, dite_false, reduceCtorEq, false_iff, id]
      rintro rfl
      exact hy hx
  have hnone : ∀ y : S, (sideLabelling E).label y = none ↔ y ∉ E := by
    intro y
    by_cases hy : y ∈ E <;> simp [sideLabelling, hy]
  constructor
  · unfold f0
    simp only [Finset.filter_congr fun y _ => hsome hA y, Finset.filter_congr fun y _ => hsome hB y,
      Finset.filter_congr fun y _ => hsome hC y, Finset.filter_congr fun y _ => hsome hD y]
  · unfold f0
    simp only [Finset.filter_congr fun y _ => hsome hA y, Finset.filter_congr fun y _ => hsome hB y,
      Finset.filter_congr fun y _ => hsome hC y, Finset.filter_congr fun y _ => hnone y]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun x hx => ?_
    have hx' : x ∈ t.leafSet := (Finset.mem_filter.1 hx).1
    exact Finset.sum_eq_single_of_mem x (Finset.mem_filter.2 ⟨hx', rfl⟩)
      fun p hp hpx => absurd (Finset.mem_filter.1 hp).2 hpx

end TreeQmc
