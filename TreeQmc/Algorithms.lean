module

public import TreeQmc.Correctness

/-!
# Algorithms 1-3 and their correctness (Supplemental Materials, Sections 5.4 and 5.6)

* **Algorithm 1**, lines 1-10, `prefixTable g t acc v`: the preorder traversal
  `p[v] ← p[v.parent] + g[v.sibling]` from `p[root] = acc`, read at the vertex `v`; lines 11-23,
  `tripletTable c g t v`: the postorder traversal `f[leaf] ← 0`,
  `f[v] ← f[v.left] + f[v.right] + c[v.left] g[v.right] + c[v.right] g[v.left]`, read at `v`.
  `algorithm1_prefix`, `algorithm1_triplets`: they compute `p₀`, `p_X`, `f_{Y,0}`, `f_{Y,X}`.
* **Algorithm 2**, `algorithm2 ℓ t`: for each internal vertex `v`, each taxon `X` below `v.left` and
  `Y ≠ X` below `v.right`, it adds `A_v[X, Y] + L_v[X, Y] + R_v[X, Y]`, computed from the tables by
  the formulas of Lemma 4 (`alg2Step`), to `B[X, Y]` and to `B[Y, X]`.
  `theorem4`: it computes `B[X, Y]` (**Theorem 4**).
* **Algorithm 3**, `algorithm3 ℓ t B`: `G[X, Y]` from `B[X, Y]` and the values at the root.
  `theorem5`: with the `B` of Algorithm 2 it computes `G[X, Y]` (**Theorem 5**).

As printed, Algorithm 1 sets `p[v]` only at the vertices that are not leaves (line 7), while
Algorithm 2 reads it at leaves (lines 11, 17, 20, 21); Algorithm 2 puts the formulas of the case
"`X` singleton, `Y` artificial" (Section 5.2) under the condition "`X` artificial, `Y` not" (lines
10-12, "where `y` is the unique leaf labeled `Y`") and the reverse (lines 15-17); its line 23
repeats line 22 where the matrix is symmetric; Algorithm 3's line 7 reads `G₁[v]`, `c_X[v]` where
the root `r` is meant. The algorithms here are those that the text of Sections 5.2-5.3 and Lemmas
4-6 describe, with these misprints read as intended (the report lists them).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

variable {S L : Type*} [DecidableEq S] [DecidableEq L]

/-- **Algorithm 1, lines 1-10**: the preorder traversal that sets `p[root] = acc` and
`p[v] ← p[v.parent] + g[v.sibling]` at every other vertex, read at the vertex `v`. -/
def prefixTable (g : Finset S → ℝ) : GeneTree S → ℝ → List Bool → ℝ
  | _, acc, [] => acc
  | .leaf _, _, _ :: _ => 0
  | .node l r, acc, false :: v => prefixTable g l (acc + g r.leafSet) v
  | .node l r, acc, true :: v => prefixTable g r (acc + g l.leafSet) v

/-- **Algorithm 1, lines 11-23** (the recurrences of Eqs. 8 and 9): the postorder traversal
`f[leaf] ← 0`, `f[v] ← f[v.left] + f[v.right] + c[v.left] g[v.right] + c[v.right] g[v.left]`, at
the root of a subtree. -/
def tripletRec (c g : Finset S → ℝ) : GeneTree S → ℝ
  | .leaf _ => 0
  | .node l r => tripletRec c g l + tripletRec c g r + c l.leafSet * g r.leafSet +
      c r.leafSet * g l.leafSet

/-- The table of `tripletRec`, read at the vertex `v` (`0` off the tree). -/
def tripletTable (c g : Finset S → ℝ) (t : GeneTree S) (v : List Bool) : ℝ :=
  ((t.subtreeAt v).map (tripletRec c g)).getD 0

variable (ℓ : Labelling S L)

/-- The labels of the leaves below the vertex `v`: "each taxa `X` below `v.left`". -/
def labelsAt (t : GeneTree S) (v : List Bool) : Finset L := (t.leafSetAt v).image ℓ.label

/-- **Algorithm 2, lines 4-21**: `A_v[X, Y] + L_v[X, Y] + R_v[X, Y]`, for `X` below `v.left` and `Y`
below `v.right`, from the tables of Algorithm 1 and the counts at `v`, by the formulas of Lemma 4.
For a singleton the leaf that it labels is found by summing over the leaves with its label below the
child, of which there is one. -/
def alg2Step (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ :=
  let vl := v ++ [false]
  let vr := v ++ [true]
  let up := t.leafSetAbove v
  match ℓ.isArt X, ℓ.isArt Y with
  | true, true =>
      cnt ℓ X (t.leafSetAt vl) * cnt ℓ Y (t.leafSetAt vr) * gXY ℓ X Y up +
        cnt ℓ Y (t.leafSetAt vr) * tripletTable (cnt ℓ X) (gXY ℓ X Y) t vl +
        cnt ℓ X (t.leafSetAt vl) * tripletTable (cnt ℓ Y) (gXY ℓ X Y) t vr
  | false, true =>
      cnt ℓ Y (t.leafSetAt vr) * gY ℓ Y up +
        cnt ℓ Y (t.leafSetAt vr) * ∑ x ∈ t.leafSetAt vl with ℓ.label x = X,
          (prefixTable (gY ℓ Y) t 0 (t.addrOf x) - prefixTable (gY ℓ Y) t 0 vl) +
        tripletTable (cnt ℓ Y) (gY ℓ Y) t vr
  | true, false =>
      cnt ℓ X (t.leafSetAt vl) * gY ℓ X up +
        tripletTable (cnt ℓ X) (gY ℓ X) t vl +
        cnt ℓ X (t.leafSetAt vl) * ∑ y ∈ t.leafSetAt vr with ℓ.label y = Y,
          (prefixTable (gY ℓ X) t 0 (t.addrOf y) - prefixTable (gY ℓ X) t 0 vr)
  | false, false =>
      g0 ℓ up +
        ∑ x ∈ t.leafSetAt vl with ℓ.label x = X,
          (prefixTable (g0 ℓ) t 0 (t.addrOf x) - prefixTable (g0 ℓ) t 0 vl) +
        ∑ y ∈ t.leafSetAt vr with ℓ.label y = Y,
          (prefixTable (g0 ℓ) t 0 (t.addrOf y) - prefixTable (g0 ℓ) t 0 vr)

/-- **Algorithm 2**: for each internal vertex `v`, each taxon `X'` below `v.left` and each taxon
`Y' ≠ X'` below `v.right`, line 22 adds the step to `B[X', Y']` and line 23 to `B[Y', X']`. The
entry `B[X, Y]` of the result. -/
def algorithm2 (t : GeneTree S) (X Y : L) : ℝ :=
  ∑ v ∈ t.internalVertices, ∑ X' ∈ labelsAt ℓ t (v ++ [false]), ∑ Y' ∈ labelsAt ℓ t (v ++ [true]),
    if X' ≠ Y' then
      (if X' = X ∧ Y' = Y then alg2Step ℓ t v X' Y' else 0) +
        (if Y' = X ∧ X' = Y then alg2Step ℓ t v X' Y' else 0)
    else 0

/-- **Algorithm 3**: `G[X, Y]` from `B[X, Y]` and the values at the root `r` of the gene tree, by
Lemma 6 and its variants for singletons. -/
def algorithm3 (t : GeneTree S) (B : L → L → ℝ) (X Y : L) : ℝ :=
  let r := t.leafSet
  match ℓ.isArt X, ℓ.isArt Y with
  | true, true => gXY ℓ X Y r * cnt ℓ X r * cnt ℓ Y r - B X Y
  | true, false =>
      (((c0 ℓ r - 1).choose 2 : ℝ) + ((c0 ℓ r - 1 : ℕ) : ℝ) * (G1 ℓ r - cnt ℓ X r) +
        ((G1 ℓ r - cnt ℓ X r) ^ 2 - (G2 ℓ r - cnt ℓ X r ^ 2)) / 2) * cnt ℓ X r - B X Y
  | false, true =>
      (((c0 ℓ r - 1).choose 2 : ℝ) + ((c0 ℓ r - 1 : ℕ) : ℝ) * (G1 ℓ r - cnt ℓ Y r) +
        ((G1 ℓ r - cnt ℓ Y r) ^ 2 - (G2 ℓ r - cnt ℓ Y r ^ 2)) / 2) * cnt ℓ Y r - B X Y
  | false, false =>
      ((c0 ℓ r - 2).choose 2 : ℝ) + ((c0 ℓ r - 2 : ℕ) : ℝ) * G1 ℓ r +
        (G1 ℓ r ^ 2 - G2 ℓ r) / 2 - B X Y

variable {ℓ} {t : GeneTree S}

/-- `supp:alg1` (lines 1-10): the preorder traversal computes the prefixes, `p[v] = ∑` of `g` over
the subtrees off the path from the root to `v`: `p₀` for `g₀` and `p_X` for `g_X`. -/
theorem algorithm1_prefix (g : Finset S → ℝ) {v : List Bool} (hv : (t.subtreeAt v).isSome) :
    prefixTable g t 0 v = t.pathSum g v := by
  sorry

/-- `supp:alg1` (lines 11-23): the postorder traversal computes `f_{Y,0}` and `f_{Y,X}` ("Algorithm 1
computes `f_{Y,0}[v]` according to the following recurrence"). -/
theorem algorithm1_triplets (ht : t.leaves.Nodup) (X Y : L) (v : List Bool) :
    tripletTable (cnt ℓ Y) (gY ℓ Y) t v = fY0 ℓ t Y v ∧
      tripletTable (cnt ℓ Y) (gXY ℓ X Y) t v = fYX ℓ t Y X v := by
  sorry

/-- **Theorem 4** (`supp:thm4`): "Let `T` be a binary tree, and let `X, Y` be taxa (`X ≠ Y`).
Algorithm 2 computes `B[X, Y]` correctly for `T`." -/
theorem theorem4 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    algorithm2 ℓ t X Y = bad ℓ t X Y := by
  sorry

/-- **Theorem 5** (`supp:thm5`): "Let `T` be a binary tree, and let `X, Y` be taxa (`X ≠ Y`).
Algorithm 3 computes `G[X, Y]` correctly for `T`", from the `B` of Algorithm 2. The singletons are
taxa of the gene tree (no missing data). -/
theorem theorem5 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y)
    (hXs : ℓ.isArt X = false → ∃ x ∈ t.leafSet, ℓ.label x = X)
    (hYs : ℓ.isArt Y = false → ∃ y ∈ t.leafSet, ℓ.label y = Y) :
    algorithm3 ℓ t (algorithm2 ℓ t) X Y = good ℓ t X Y := by
  sorry

end TreeQmc
