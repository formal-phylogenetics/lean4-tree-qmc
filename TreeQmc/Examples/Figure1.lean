module

public import TreeQmc.QuartetGraph
public import TreeQmc.Importance

/-!
# Fig. 1: quartet weights without and with normalization

Han, Molloy 2023, Fig. 1. The species are `0, …, 10`. The divide phase gives the subproblem
`{1, 2, 8, 10, Y, Z}`, with the artificial taxa `Y = {3, 4, 5}` and `Z = {0, 6, 7, 9}` (`Z` contains
the earlier artificial taxon `X = {0, 9}`). The gene tree of the figure, read from it: on the path
`a - b - d - f - g - h - i`, the leaves `1, 10` hang at `a`, the cherry `(7, 6)` at `b`, the cherry
`(5, 3)` at `d`, the leaves `4`, `9`, `0` at `f`, `g`, `h`, and `2, 8` at `i`. It is given here
rooted on the edge `a - b` (`fig1Tree`).

The table of the figure, for the quartets `1,2|8,10`, `1,8|2,10`, `1,10|2,8`, `1,2|Z,Y`, `1,Z|2,Y`,
`1,Y|2,Z`, without normalization (`n0`), with uniform normalization (`n1`, `I(m) = |M|⁻¹`) and
with nonuniform normalization (`n2`, Eq. 5 with `T_Y = (3, 4, 5)Y` and `T_Z = (6, 7, (0, 9)X)Z`):

| quartet | n0 | n1 | n2 |
| --- | --- | --- | --- |
| 1,2\|8,10 | 0 | 0 | 0 |
| 1,8\|2,10 | 0 | 0 | 0 |
| 1,10\|2,8 | 1 | 1 | 1 |
| 1,2\|Z,Y | 0 | 0 | 0 |
| 1,Z\|2,Y | 6 | 1/2 | 2/3 |
| 1,Y\|2,Z | 6 | 1/2 | 1/3 |
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics

/-- The labels of the subproblem `{1, 2, 8, 10, Y, Z}` of Fig. 1. -/
inductive Fig1Label
  | s1 | s2 | s8 | s10 | Y | Z
  deriving DecidableEq

/-- The gene tree of Fig. 1, rooted on the edge between the vertex of `1, 10` and that of `(7, 6)`. -/
def fig1Tree : GeneTree (Fin 11) :=
  .node (.node (.leaf 1) (.leaf 10))
    (.node (.node (.leaf 7) (.leaf 6))
      (.node (.node (.leaf 5) (.leaf 3))
        (.node (.leaf 4) (.node (.leaf 9) (.node (.leaf 0) (.node (.leaf 2) (.leaf 8)))))))

/-- The labels of the species in the subproblem `{1, 2, 8, 10, Y, Z}`. -/
def fig1Label : Fin 11 → Fig1Label
  | 1 => .s1 | 2 => .s2 | 8 => .s8 | 10 => .s10
  | 3 => .Y | 4 => .Y | 5 => .Y
  | _ => .Z

/-- `Y` and `Z` are the artificial taxa. -/
def fig1IsArt : Fig1Label → Bool
  | .Y => true | .Z => true | _ => false

/-- `T_Y = (3, 4, 5)Y`. -/
def exampleTY : RTree (Fin 11) := .node [.leaf 3, .leaf 4, .leaf 5]

/-- The labelling without normalization (`n0`): every importance value is 1. -/
def fig1N0 : Labelling (Fin 11) Fig1Label := ⟨fig1Label, fig1IsArt, fun _ => 1⟩

/-- The labelling with uniform normalization (`n1`): `I(m) = |M|⁻¹`. -/
def fig1N1 : Labelling (Fin 11) Fig1Label :=
  ⟨fig1Label, fig1IsArt, fun m => ((univ.filter fun n => fig1Label n = fig1Label m).card : ℝ)⁻¹⟩

/-- The labelling with nonuniform normalization (`n2`): Eq. 5 on `T_Y` and `T_Z`. -/
def fig1N2 : Labelling (Fin 11) Fig1Label :=
  ⟨fig1Label, fig1IsArt, fun m =>
    match fig1Label m with
    | .Y => exampleTY.importance m
    | .Z => exampleTZ.importance m
    | _ => 1⟩

/-- The species of each label of the subproblem. -/
private def ex_cls : Fig1Label → Finset (Fin 11)
  | .s1 => {1} | .s2 => {2} | .s8 => {8} | .s10 => {10} | .Y => {3, 4, 5} | .Z => {0, 6, 7, 9}

/-- The leaves of `fig1Tree` labelled `D` are the species of `D`. -/
private lemma ex_filter_eq (D : Fig1Label) :
    (fig1Tree.leafSet.filter fun m => fig1Label m = D) = ex_cls D := by
  cases D <;> decide

/-- Eq. 3 on `fig1Tree`, as a sum over the species of each label. -/
private lemma ex_f_eq (ℓ : Labelling (Fin 11) Fig1Label) (hℓ : ℓ.label = fig1Label)
    (M N O P : Fig1Label) :
    f ℓ fig1Tree M N O P = ∑ m ∈ ex_cls M, ∑ n ∈ ex_cls N, ∑ o ∈ ex_cls O, ∑ p ∈ ex_cls P,
      ℓ.imp m * ℓ.imp n * ℓ.imp o * ℓ.imp p * if fig1Tree.Displays m n o p then 1 else 0 := by
  obtain ⟨lab, art, imp⟩ := ℓ
  simp only at hℓ
  subst hℓ
  simp only [f, ex_filter_eq]

/-- The number of quartets `m, n | o, p` displayed by `fig1Tree` with `m, n, o, p` labelled
`M, N, O, P`. -/
private def ex_f0N (M N O P : Fig1Label) : ℕ :=
  ∑ m ∈ ex_cls M, ∑ n ∈ ex_cls N, ∑ o ∈ ex_cls O, ∑ p ∈ ex_cls P,
    if fig1Tree.Displays m n o p then 1 else 0

/-- Eq. 1 on `fig1Tree` counts the displayed quartets. -/
private lemma ex_f0_eq (ℓ : Labelling (Fin 11) Fig1Label) (hℓ : ℓ.label = fig1Label)
    (M N O P : Fig1Label) : f0 ℓ fig1Tree M N O P = ex_f0N M N O P := by
  obtain ⟨lab, art, imp⟩ := ℓ
  simp only at hℓ
  subst hℓ
  simp only [f0, ex_filter_eq, ex_f0N, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Without normalization, Eq. 3 counts the displayed quartets. -/
private lemma ex_fN0_eq (M N O P : Fig1Label) : f fig1N0 fig1Tree M N O P = ex_f0N M N O P := by
  rw [ex_f_eq fig1N0 rfl]
  have h1 : ∀ m, fig1N0.imp m = 1 := fun _ => rfl
  simp only [h1, one_mul, ex_f0N, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The number of species with the label of `m`: three for `Y`, four for `Z`, one for a
singleton. -/
private lemma ex_card (m : Fin 11) : (univ.filter fun n => fig1Label n = fig1Label m).card =
    if fig1Label m = .Y then 3 else if fig1Label m = .Z then 4 else 1 := by
  revert m; decide

/-- The importance values of the uniform normalization. -/
private lemma ex_imp1 : fig1N1.imp 0 = 1 / 4 ∧ fig1N1.imp 1 = 1 ∧ fig1N1.imp 2 = 1 ∧
    fig1N1.imp 3 = 1 / 3 ∧ fig1N1.imp 4 = 1 / 3 ∧ fig1N1.imp 5 = 1 / 3 ∧ fig1N1.imp 6 = 1 / 4 ∧
    fig1N1.imp 7 = 1 / 4 ∧ fig1N1.imp 8 = 1 ∧ fig1N1.imp 9 = 1 / 4 ∧ fig1N1.imp 10 = 1 := by
  simp +decide [fig1N1, ex_card]

/-- The importance values of the nonuniform normalization: `1/3` for each species of `Y` and for
`6, 7`, `1/6` for `0, 9`. -/
private lemma ex_imp2 : fig1N2.imp 0 = 1 / 6 ∧ fig1N2.imp 1 = 1 ∧ fig1N2.imp 2 = 1 ∧
    fig1N2.imp 3 = 1 / 3 ∧ fig1N2.imp 4 = 1 / 3 ∧ fig1N2.imp 5 = 1 / 3 ∧ fig1N2.imp 6 = 1 / 3 ∧
    fig1N2.imp 7 = 1 / 3 ∧ fig1N2.imp 8 = 1 ∧ fig1N2.imp 9 = 1 / 6 ∧ fig1N2.imp 10 = 1 := by
  obtain ⟨h6, h7, h0, h9⟩ := main_eq5_example
  have hY : ∀ y : Fin 11, y = 3 ∨ y = 4 ∨ y = 5 → exampleTY.importance y = 1 / 3 := by
    rintro y (rfl | rfl | rfl) <;>
      simp [exampleTY, RTree.importance, RTree.outdegrees, RTree.leaves]
  exact ⟨h0, rfl, rfl, hY 3 (by simp), hY 4 (by simp), hY 5 (by simp), h6, h7, rfl, h9, rfl⟩

/-- **Fig. 1**, the table (`fig1:votes`). -/
theorem fig1_table :
    (f fig1N0 fig1Tree .s1 .s2 .s8 .s10 = 0 ∧ f fig1N1 fig1Tree .s1 .s2 .s8 .s10 = 0 ∧
      f fig1N2 fig1Tree .s1 .s2 .s8 .s10 = 0) ∧
    (f fig1N0 fig1Tree .s1 .s8 .s2 .s10 = 0 ∧ f fig1N1 fig1Tree .s1 .s8 .s2 .s10 = 0 ∧
      f fig1N2 fig1Tree .s1 .s8 .s2 .s10 = 0) ∧
    (f fig1N0 fig1Tree .s1 .s10 .s2 .s8 = 1 ∧ f fig1N1 fig1Tree .s1 .s10 .s2 .s8 = 1 ∧
      f fig1N2 fig1Tree .s1 .s10 .s2 .s8 = 1) ∧
    (f fig1N0 fig1Tree .s1 .s2 .Z .Y = 0 ∧ f fig1N1 fig1Tree .s1 .s2 .Z .Y = 0 ∧
      f fig1N2 fig1Tree .s1 .s2 .Z .Y = 0) ∧
    (f fig1N0 fig1Tree .s1 .Z .s2 .Y = 6 ∧ f fig1N1 fig1Tree .s1 .Z .s2 .Y = 1 / 2 ∧
      f fig1N2 fig1Tree .s1 .Z .s2 .Y = 2 / 3) ∧
    (f fig1N0 fig1Tree .s1 .Y .s2 .Z = 6 ∧ f fig1N1 fig1Tree .s1 .Y .s2 .Z = 1 / 2 ∧
      f fig1N2 fig1Tree .s1 .Y .s2 .Z = 1 / 3) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [ex_fN0_eq]; norm_cast)
    | (simp only [ex_f_eq fig1N1 rfl, ex_f_eq fig1N2 rfl]
       norm_num +decide [ex_cls, Finset.sum_insert, ex_imp1, ex_imp2])

/-- `fig1:votes`, the caption: "quartet `1, Y|2, Z` gets six votes by taking either species 5, 3, or 4 for label
`Y` and either species 0 or 9 for label `Z`". -/
theorem fig1_caption_votes (y z : Fin 11) (hy : fig1Label y = .Y) (hz : fig1Label z = .Z) :
    fig1Tree.Displays 1 y 2 z ↔ z = 0 ∨ z = 9 := by
  revert y z
  decide

/-- `fig1:votes`, the caption: "In the uniform normalization scheme (column n1), we simply divide column n0 by
the total number of votes cast in the unnormalized case": twelve votes on `{1, 2, Y, Z}` and one on
`{1, 2, 8, 10}`. -/
theorem fig1_votes_cast :
    f0 fig1N0 fig1Tree .s1 .s2 .Z .Y + f0 fig1N0 fig1Tree .s1 .Z .s2 .Y +
        f0 fig1N0 fig1Tree .s1 .Y .s2 .Z = 12 ∧
      f0 fig1N0 fig1Tree .s1 .s2 .s8 .s10 + f0 fig1N0 fig1Tree .s1 .s8 .s2 .s10 +
        f0 fig1N0 fig1Tree .s1 .s10 .s2 .s8 = 1 := by
  simp only [ex_f0_eq fig1N0 rfl]
  norm_cast

/-- The gene tree of Fig. 1 without the species `0`: a gene tree with a missing species. -/
def fig1TreeMissing : GeneTree (Fin 11) :=
  .node (.node (.leaf 1) (.leaf 10))
    (.node (.node (.leaf 7) (.leaf 6))
      (.node (.node (.leaf 5) (.leaf 3))
        (.node (.leaf 4) (.node (.leaf 9) (.node (.leaf 2) (.leaf 8))))))

/-- The leaves of `fig1TreeMissing` labelled `D`: those of `fig1Tree` but `0`. -/
private lemma ex_filter_missing (D : Fig1Label) :
    (fig1TreeMissing.leafSet.filter fun m => fig1Label m = D) = (ex_cls D).erase 0 := by
  cases D <;> decide

/-- `main:n2-normalizes-missing`: `main:n2-normalizes` needs every species in the gene tree. On the gene tree of Fig. 1
without the species `0`, the importance values of the leaves labelled `Z` sum to `5/6`, and the three
quartet trees on `{1, 2, Y, Z}` share `5/6` of a vote, not one: the importance values of Eq. 5,
shared by all the gene trees, normalize the weights of a gene tree only when every species is one
of its leaves. (Han, Molloy 2025, *Improved robustness to gene tree incompleteness, estimation
errors, and systematic homology errors with weighted TREE-QMC*, Syst. Biol., recompute the values for
each gene tree.) -/
theorem fig1_missing_not_normalized :
    ∑ m ∈ fig1TreeMissing.leafSet with fig1Label m = .Z, fig1N2.imp m = 5 / 6 ∧
      f fig1N2 fig1TreeMissing .s1 .s2 .Z .Y + f fig1N2 fig1TreeMissing .s1 .Z .s2 .Y +
        f fig1N2 fig1TreeMissing .s1 .Y .s2 .Z = 5 / 6 := by
  obtain ⟨h0, -, -, h3, h4, h5, h6, h7, -, h9, -⟩ := ex_imp2
  have hlab : fig1N2.label = fig1Label := rfl
  refine ⟨?_, ?_⟩
  · rw [ex_filter_missing]
    norm_num +decide [ex_cls, Finset.sum_insert, h6, h7, h9]
  · simp only [f, hlab, ex_filter_missing]
    norm_num +decide [ex_cls, Finset.sum_insert, h3, h4, h5, h6, h7, h9,
      show fig1N2.imp 1 = 1 from rfl, show fig1N2.imp 2 = 1 from rfl]

end TreeQmc
