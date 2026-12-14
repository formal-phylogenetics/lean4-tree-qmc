module

public import TreeQmc.QuartetGraph

/-!
# Case 1: two singletons in a multilabeled gene tree

Han, Molloy 2023, Methods, "Computing the bad edges given a multilabeled gene tree" and
"Normalizing quartet weights while computing the bad edges"; Supplemental Materials, Section 5.1.

With the modified binomial coefficient `g₀` (Eq. 11, `TreeQmc.g0`), whose meaning is Lemma 1
(`TreeQmc.lemma1`), the prefixes become `p₀[v] = p₀[v.parent] + g₀[v.sibling]` (Eq. 12, `p0`), and
for singletons `X, Y` with leaves `x` below `lca(x, y).left` and `y` below `lca(x, y).right`,
`B[X, Y] = g₀[lca(x, y).above] + (p₀[x] - p₀[lca(x, y).left]) + (p₀[y] - p₀[lca(x, y).right])`
(`equation12`). Lemma 2 gives the good edges from the bad ones (`lemma2`).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)

/-- `p₀[v]` (Eq. 12): the prefix of `v` for the modified binomial coefficient `g₀`,
`p₀[v] = p₀[v.parent] + g₀[v.sibling]`. -/
def p0 (t : GeneTree S) (v : List Bool) : ℝ := t.pathSum (g0 ℓ) v

/-- `p_Y[v]` (Supplement, Section 5.2): the prefix of `v` for `g_Y`,
`p_Y[v] = p_Y[v.parent] + g_Y[v.sibling]`. -/
def pY (t : GeneTree S) (Y : L) (v : List Bool) : ℝ := t.pathSum (gY ℓ Y) v

variable {ℓ} {t : GeneTree S}

/-- **Eq. 12** (`eq:12`). For singletons `X ≠ Y` labelling the leaves `x` below `lca(x, y).left`
and `y`: `B[X, Y] = A[X, Y] + L[X, Y] + R[X, Y]` with `A[X, Y] = g₀[lca(x, y).above]`,
`L[X, Y] = p₀[x] - p₀[lca(x, y).left]` and `R[X, Y] = p₀[y] - p₀[lca(x, y).right]`. -/
theorem equation12 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxa : ℓ.isArt (ℓ.label x) = false) (hya : ℓ.isArt (ℓ.label y) = false)
    (hxy : x ≠ y) (hleft : x ∈ t.leafSetAt (t.lca x y ++ [false])) :
    bad ℓ t (ℓ.label x) (ℓ.label y) =
      g0 ℓ (t.leafSetAbove (t.lca x y)) +
        (p0 ℓ t (t.addrOf x) - p0 ℓ t (t.lca x y ++ [false])) +
        (p0 ℓ t (t.addrOf y) - p0 ℓ t (t.lca x y ++ [true])) := by
  sorry

/-- **Lemma 2** (`supp:lem2`; main text, Eq. 15). For singletons `X ≠ Y` labelling leaves of the
multilabeled gene tree `T` with root `r`: `G[X, Y] + B[X, Y] = C(c₀[r] - 2, 2) +
(c₀[r] - 2) G₁[r] + (G₁[r]² - G₂[r]) / 2`. -/
theorem lemma2 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxa : ℓ.isArt (ℓ.label x) = false) (hya : ℓ.isArt (ℓ.label y) = false)
    (hxy : x ≠ y) :
    good ℓ t (ℓ.label x) (ℓ.label y) + bad ℓ t (ℓ.label x) (ℓ.label y) =
      ((c0 ℓ t.leafSet - 2).choose 2 : ℝ) + ((c0 ℓ t.leafSet - 2 : ℕ) : ℝ) * G1 ℓ t.leafSet +
        (G1 ℓ t.leafSet ^ 2 - G2 ℓ t.leafSet) / 2 := by
  sorry

end TreeQmc
