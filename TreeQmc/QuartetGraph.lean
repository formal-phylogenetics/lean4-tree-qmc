module

public import TreeQmc.Labels
public import TreeQmc.Foundations.Quartets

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
  sorry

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

/-- The weight of a quartet tree on labels is `f(M, N | O, P)` summed over the gene trees, for any
way of writing it as `M, N | O, P`. -/
theorem quartetWeight_eq {k : ℕ} (ts : Fin k → GeneTree S) (hts : ∀ i, (ts i).leaves.Nodup)
    {q : QuartetTree L} {M N O P : L} (hq : q.val = {{M, N}, {O, P}}) :
    quartetWeight ℓ ts q = ∑ i, f ℓ (ts i) M N O P := by
  sorry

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
  sorry

/-- **The quartet graph from the gene trees** (`main:direct`). Summed over the gene trees,
TREE-QMC's `B[X, Y]` is the bad edge of wQMC's quartet graph for the quartet weights of Eq. 3:
"we provide an algorithm to build the (normalized) quartet graph directly from the input gene
trees". -/
theorem badEdge_quartetWeight [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S)
    (hts : ∀ i, (ts i).leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    badEdge (quartetWeight ℓ ts) X Y = ∑ i, bad ℓ (ts i) X Y := by
  sorry

/-- **The quartet graph from the gene trees** (`main:direct`), for the good edges. -/
theorem goodEdge_quartetWeight [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S)
    (hts : ∀ i, (ts i).leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    goodEdge (quartetWeight ℓ ts) X Y = ∑ i, good ℓ (ts i) X Y := by
  sorry

/-! ### Normalization -/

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
  sorry

/-- `main:votes-artificial`: "Otherwise, each gene tree casts `|M| · |N| · |O| · |P|` votes"
(no missing data: every species is a leaf of the binary gene tree). -/
theorem main_votes_artificial [Fintype S] {t : GeneTree S} (ht : t.leaves.Nodup)
    (hu : t.leafSet = univ) {M N O P : L} (h4 : ({M, N, O, P} : Finset L).card = 4) :
    f0 ℓ t M N O P + f0 ℓ t M O N P + f0 ℓ t M P N O =
      labelCard ℓ M * labelCard ℓ N * labelCard ℓ O * labelCard ℓ P := by
  sorry

/-- `main:eq3-eq2`: "Equation 3 reduces to Equation 2 when `I(m) = |M|⁻¹` for all `m ∈ M`". -/
theorem main_eq3_eq2 [Fintype S] (hI : ∀ m, ℓ.imp m = (labelCard ℓ (ℓ.label m) : ℝ)⁻¹)
    (t : GeneTree S) (M N O P : L) : f ℓ t M N O P = f1 ℓ t M N O P := by
  sorry

/-- `main:eq3-eq1`: "In the unnormalized (n0) case, we assign all species an importance value of 1
so that Equation 3 reduces to Equation 1". -/
theorem main_eq3_eq1 (hI : ∀ m, ℓ.imp m = 1) (t : GeneTree S) (M N O P : L) :
    f ℓ t M N O P = f0 ℓ t M N O P := by
  sorry

/-- **Eq. 4** (`eq:4`): "the quartet weights will be normalized whenever Equation 3
corresponds to a weighted average, meaning that `∑_{m ∈ M, n ∈ N, o ∈ O, p ∈ P} I(m, n, o, p) = 1`.
It is easy to see that this will be the case whenever `∑_{m ∈ M} I(m) = 1` (and similarly for `N,
O, P`)", for the species `s` (the leaves of a gene tree). -/
theorem equation4 (s : Finset S) {M N O P : L}
    (hM : ∑ m ∈ s with ℓ.label m = M, ℓ.imp m = 1) (hN : ∑ n ∈ s with ℓ.label n = N, ℓ.imp n = 1)
    (hO : ∑ o ∈ s with ℓ.label o = O, ℓ.imp o = 1) (hP : ∑ p ∈ s with ℓ.label p = P, ℓ.imp p = 1) :
    ∑ m ∈ s with ℓ.label m = M, ∑ n ∈ s with ℓ.label n = N, ∑ o ∈ s with ℓ.label o = O,
      ∑ p ∈ s with ℓ.label p = P, ℓ.imp m * ℓ.imp n * ℓ.imp o * ℓ.imp p = 1 := by
  sorry

/-- `main:one-vote`: "With normalization, each gene tree gets one vote for each subset of four
labels, although this vote can be split across the three possible quartets". -/
theorem main_one_vote {t : GeneTree S} (ht : t.leaves.Nodup) {M N O P : L}
    (h4 : ({M, N, O, P} : Finset L).card = 4)
    (hnorm : ∀ D ∈ ({M, N, O, P} : Finset L), ∑ m ∈ t.leafSet with ℓ.label m = D, ℓ.imp m = 1) :
    f ℓ t M N O P + f ℓ t M O N P + f ℓ t M P N O = 1 := by
  sorry

/-- `main:one-vote`, on the weights of the quartet graph: with every species a leaf of each binary
gene tree and the importance values of each label summing to 1, the three quartet trees on four
labels have weights summing to the number of gene trees. -/
theorem quartetWeight_treesOn [Fintype S] [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S)
    (hts : ∀ i, (ts i).leaves.Nodup ∧ (ts i).leafSet = univ) {q : Finset L} (hq : q.card = 4)
    (hnorm : ∀ D ∈ q, ∑ m with ℓ.label m = D, ℓ.imp m = 1) :
    ∑ r ∈ treesOn q, quartetWeight ℓ ts r = k := by
  sorry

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
  sorry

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
  sorry

end TreeQmc
