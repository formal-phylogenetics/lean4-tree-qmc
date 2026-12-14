module

public import TreeQmc.Case1

/-!
# The bad and good edges, vertex by vertex (Supplemental Materials, Sections 5.2, 5.3 and 5.6)

For taxa `X ≠ Y` (singletons or artificial taxa), the quartets `m, n | z, w` with `X, Y` siblings
are counted at the lowest common ancestor `v` of `m` and `n`:

* `Bv ℓ t v X Y` (`B_v[X, Y]`): those with `m` labelled `X` below `v.left` and `n` labelled `Y`
  below `v.right`; `Av`, `Lv`, `Rv`: those among them with `z, w` above `v`, both below `v.left`,
  both below `v.right` (Lemma 4).
* `supp_equation3`: `B[X, Y] = B[Y, X] = ∑_{v ∈ V(T)} (B_v[X, Y] + B_v[Y, X])` (Eq. 3).
* `Bv_eq`: `B_v = A_v + L_v + R_v`, the step of the proof of Lemma 5 that the other placements of
  `z, w` give no quartet with `X, Y` siblings; `lemma5`.
* `supp_case2_zero`: for a singleton `X`, `B_v[X, Y] = B_v[Y, X] = 0` off the path from its leaf to
  the root.
* `fY0` (`f_{Y,0}[u]`, the triplets `((W, Z), Y)` below `u`) and `fYX` (`f_{Y,X}[u]`, those with
  `W, Z ≠ X`), as the proof of Lemma 4 writes them, with their recurrences (Eqs. 8 and 9,
  `supp_equation8`, `supp_equation9`).
* `lemma4_R`, `lemma4_L`, `lemma4_A`: **Lemma 4** (Eqs. 14-16).
* `lemma6`: **Lemma 6** (Eq. 17), with the variants for singletons.
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)

/-- The total weight `I(m) I(n) I(z) I(w)` of the quartets `m, n | z, w` displayed by `t` with `m`
labelled `X` below `v.left`, `n` labelled `Y` below `v.right`, and `z, w` in `Z` labelled by two
distinct labels other than `X, Y`. -/
def quartetsAt (t : GeneTree S) (v : List Bool) (Z : Finset S) (X Y : L) : ℝ :=
  (∑ m ∈ t.leafSetAt (v ++ [false]), ∑ n ∈ t.leafSetAt (v ++ [true]), ∑ z ∈ Z, ∑ w ∈ Z,
    if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
        ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ t.Displays m n z w
      then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0) / 2

/-- `B_v[X, Y]`: the quartets with `X, Y` siblings, `X` labelling a leaf below `v.left` and `Y` one
below `v.right`. -/
def Bv (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ := quartetsAt ℓ t v t.leafSet X Y

/-- `A_v[X, Y]`: those of `B_v[X, Y]` with `z, w` above `v`. -/
def Av (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ :=
  quartetsAt ℓ t v (t.leafSetAbove v) X Y

/-- `L_v[X, Y]`: those of `B_v[X, Y]` with `z, w` below `v.left`. -/
def Lv (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ :=
  quartetsAt ℓ t v (t.leafSetAt (v ++ [false])) X Y

/-- `R_v[X, Y]`: those of `B_v[X, Y]` with `z, w` below `v.right`. -/
def Rv (t : GeneTree S) (v : List Bool) (X Y : L) : ℝ :=
  quartetsAt ℓ t v (t.leafSetAt (v ++ [true])) X Y

/-- `f_{Y,0}[u]` (Supplement, Eq. 7 and the proof of Lemma 4): the triplets `((W, Z), Y)` below
`u`, `∑_{n ∈ L(u) : N = Y} I(n) ∑_{u' ∈ P(u, n)} g_Y[u']`. -/
def fY0 (t : GeneTree S) (Y : L) (u : List Bool) : ℝ :=
  ∑ n ∈ t.leafSetAt u with ℓ.label n = Y,
    ℓ.imp n * ∑ u' ∈ offPath u (t.addrOf n), gY ℓ Y (t.leafSetAt u')

/-- `f_{Y,X}[u]` (Supplement, Eq. 9 and the proof of Lemma 4): the triplets `((W, Z), Y)` below `u`
with `W, Z ≠ X`, `∑_{n ∈ L(u) : N = Y} I(n) ∑_{u' ∈ P(u, n)} g_{X,Y}[u']`. -/
def fYX (t : GeneTree S) (Y X : L) (u : List Bool) : ℝ :=
  ∑ n ∈ t.leafSetAt u with ℓ.label n = Y,
    ℓ.imp n * ∑ u' ∈ offPath u (t.addrOf n), gXY ℓ X Y (t.leafSetAt u')

variable {ℓ} {t : GeneTree S}

/-- **Supplement, Eq. 3** (`supp:eq:3`): `B[X, Y] = B[Y, X] = ∑_{v ∈ V(T)} (B_v[X, Y] + B_v[Y, X])`. -/
theorem supp_equation3 (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    bad ℓ t X Y = bad ℓ t Y X ∧
      bad ℓ t X Y = ∑ v ∈ t.internalVertices, (Bv ℓ t v X Y + Bv ℓ t v Y X) := by
  sorry

/-- `supp:lem5`, the proof: `B_v[X, Y] = A_v[X, Y] + L_v[X, Y] + R_v[X, Y]`: a quartet `m, n | z, w` with `m` below `v.left`
and `n` below `v.right` has `z, w` both above `v`, both below `v.left` or both below `v.right` (the
proof of Lemma 5). -/
theorem Bv_eq (ht : t.leaves.Nodup) (v : List Bool) (X Y : L) :
    Bv ℓ t v X Y = Av ℓ t v X Y + Lv ℓ t v X Y + Rv ℓ t v X Y := by
  sorry

/-- `supp:case2-zero`: for a singleton `X` labelling the leaf `x`, "both of these quantities
[`B_v[X, Y]` and `B_v[Y, X]`] will equal zero (and do not need to be computed) for vertices that
are not on the path from the singleton `X` to the root". -/
theorem supp_case2_zero (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {x : S}
    (hx : ℓ.isArt (ℓ.label x) = false) {v : List Bool} (hv : ¬ v <+: t.addrOf x) (Y : L) :
    Bv ℓ t v (ℓ.label x) Y = 0 ∧ Bv ℓ t v Y (ℓ.label x) = 0 := by
  sorry

/-- **Supplement, Eq. 8** (`supp:eq:8`), the recurrence of `f_{Y,0}` that Algorithm 1 computes:
`f_{Y,0}[leaf] = 0` and `f_{Y,0}[u] = f_{Y,0}[u.left] + f_{Y,0}[u.right] + c_Y[u.left] g_Y[u.right] +
c_Y[u.right] g_Y[u.left]`. -/
theorem supp_equation8 (ht : t.leaves.Nodup) (Y : L) {u : List Bool} :
    (∀ z, t.subtreeAt u = some (.leaf z) → fY0 ℓ t Y u = 0) ∧
      (t.IsInternal u → fY0 ℓ t Y u =
        fY0 ℓ t Y (u ++ [false]) + fY0 ℓ t Y (u ++ [true]) +
          cnt ℓ Y (t.leafSetAt (u ++ [false])) * gY ℓ Y (t.leafSetAt (u ++ [true])) +
          cnt ℓ Y (t.leafSetAt (u ++ [true])) * gY ℓ Y (t.leafSetAt (u ++ [false]))) := by
  sorry

/-- **Supplement, Eq. 9** (`supp:eq:9`), the recurrence of `f_{Y,X}`: `f_{Y,X}[v] = f_{Y,X}[v.left] +
f_{Y,X}[v.right] + c_Y[v.left] g_{X,Y}[v.right] + c_Y[v.right] g_{X,Y}[v.left]`, and `0` at a leaf. -/
theorem supp_equation9 (ht : t.leaves.Nodup) (Y X : L) {u : List Bool} :
    (∀ z, t.subtreeAt u = some (.leaf z) → fYX ℓ t Y X u = 0) ∧
      (t.IsInternal u → fYX ℓ t Y X u =
        fYX ℓ t Y X (u ++ [false]) + fYX ℓ t Y X (u ++ [true]) +
          cnt ℓ Y (t.leafSetAt (u ++ [false])) * gXY ℓ X Y (t.leafSetAt (u ++ [true])) +
          cnt ℓ Y (t.leafSetAt (u ++ [true])) * gXY ℓ X Y (t.leafSetAt (u ++ [false]))) := by
  sorry

/-- **Lemma 4, Eq. 14** (`supp:lem4`): `R_v[X, Y]`, the quartets with `Z, W` below `v.right`, for a
taxon `X` below `v.left` and `Y` below `v.right`:
`c_X[v.left] f_{Y,X}[v.right]` if both are artificial; `f_{Y,0}[v.right]` if only `Y` is;
`c_X[v.left] (p_X[y] - p_X[v.right])` if only `X` is; `p₀[y] - p₀[v.right]` if both are
singletons, `y` the leaf labelled `Y`. -/
theorem lemma4_R (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {v : List Bool} (hv : t.IsInternal v)
    {X Y : L} (hXY : X ≠ Y) (hX : ∃ m ∈ t.leafSetAt (v ++ [false]), ℓ.label m = X)
    (hY : ∃ n ∈ t.leafSetAt (v ++ [true]), ℓ.label n = Y) :
    (ℓ.isArt X = true → ℓ.isArt Y = true →
        Rv ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) * fYX ℓ t Y X (v ++ [true])) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = true → Rv ℓ t v X Y = fY0 ℓ t Y (v ++ [true])) ∧
      (ℓ.isArt X = true → ℓ.isArt Y = false → ∀ y ∈ t.leafSetAt (v ++ [true]), ℓ.label y = Y →
        Rv ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) *
          (pY ℓ t X (t.addrOf y) - pY ℓ t X (v ++ [true]))) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = false → ∀ y ∈ t.leafSetAt (v ++ [true]), ℓ.label y = Y →
        Rv ℓ t v X Y = p0 ℓ t (t.addrOf y) - p0 ℓ t (v ++ [true])) := by
  sorry

/-- **Lemma 4, Eq. 15** (`supp:lem4`): `L_v[X, Y]`, the quartets with `Z, W` below `v.left`:
`c_Y[v.right] f_{X,Y}[v.left]` if both are artificial; `f_{X,0}[v.left]` if only `X` is;
`c_Y[v.right] (p_Y[x] - p_Y[v.left])` if only `Y` is; `p₀[x] - p₀[v.left]` if both are
singletons, `x` the leaf labelled `X`. Eq. 15 as printed attaches the two middle cases to the
opposite conditions, a misprint (the report lists it). -/
theorem lemma4_L (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {v : List Bool} (hv : t.IsInternal v)
    {X Y : L} (hXY : X ≠ Y) (hX : ∃ m ∈ t.leafSetAt (v ++ [false]), ℓ.label m = X)
    (hY : ∃ n ∈ t.leafSetAt (v ++ [true]), ℓ.label n = Y) :
    (ℓ.isArt X = true → ℓ.isArt Y = true →
        Lv ℓ t v X Y = cnt ℓ Y (t.leafSetAt (v ++ [true])) * fYX ℓ t X Y (v ++ [false])) ∧
      (ℓ.isArt X = true → ℓ.isArt Y = false → Lv ℓ t v X Y = fY0 ℓ t X (v ++ [false])) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = true → ∀ x ∈ t.leafSetAt (v ++ [false]), ℓ.label x = X →
        Lv ℓ t v X Y = cnt ℓ Y (t.leafSetAt (v ++ [true])) *
          (pY ℓ t Y (t.addrOf x) - pY ℓ t Y (v ++ [false]))) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = false → ∀ x ∈ t.leafSetAt (v ++ [false]), ℓ.label x = X →
        Lv ℓ t v X Y = p0 ℓ t (t.addrOf x) - p0 ℓ t (v ++ [false])) := by
  sorry

/-- **Lemma 4, Eq. 16** (`supp:lem4`): `A_v[X, Y]`, the quartets with `Z, W` above `v`:
`c_X[v.left] c_Y[v.right] g_{X,Y}[v.above]` if both are artificial; `c_Y[v.right] g_Y[v.above]` if
only `Y` is; `c_X[v.left] g_X[v.above]` if only `X` is; `g₀[v.above]` if both are singletons.
Eq. 16 as printed has `c_Y[v.left]` and `c_X[v.right]` in the middle cases, a misprint (the report
lists it). -/
theorem lemma4_A (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {v : List Bool} (hv : t.IsInternal v)
    {X Y : L} (hXY : X ≠ Y) (hX : ∃ m ∈ t.leafSetAt (v ++ [false]), ℓ.label m = X)
    (hY : ∃ n ∈ t.leafSetAt (v ++ [true]), ℓ.label n = Y) :
    (ℓ.isArt X = true → ℓ.isArt Y = true →
        Av ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) * cnt ℓ Y (t.leafSetAt (v ++ [true])) *
          gXY ℓ X Y (t.leafSetAbove v)) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = true →
        Av ℓ t v X Y = cnt ℓ Y (t.leafSetAt (v ++ [true])) * gY ℓ Y (t.leafSetAbove v)) ∧
      (ℓ.isArt X = true → ℓ.isArt Y = false →
        Av ℓ t v X Y = cnt ℓ X (t.leafSetAt (v ++ [false])) * gY ℓ X (t.leafSetAbove v)) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = false → Av ℓ t v X Y = g0 ℓ (t.leafSetAbove v)) := by
  sorry

/-- **Lemma 5** (`supp:lem5`): `B[X, Y] = ∑_{v ∈ V(T)} (A_v[X, Y] + L_v[X, Y] + R_v[X, Y] +
A_v[Y, X] + L_v[Y, X] + R_v[Y, X])`. -/
theorem lemma5 (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    bad ℓ t X Y = ∑ v ∈ t.internalVertices,
      (Av ℓ t v X Y + Lv ℓ t v X Y + Rv ℓ t v X Y + Av ℓ t v Y X + Lv ℓ t v Y X + Rv ℓ t v Y X) := by
  sorry

/-- **Lemma 6** (`supp:lem6`, Eq. 17): `G[X, Y] + B[X, Y] = g_{X,Y}[r] c_X[r] c_Y[r]` at the root `r`
for artificial taxa `X ≠ Y`; for a singleton, "set `c_X[r] = 1` ... compute `g_{X,Y}[r]` by setting
`c_X[r]` to 0 and subtracting 1 from `c₀[r]`", the formulas of Algorithm 3. The singletons are
taxa of the gene tree (no missing data). -/
theorem lemma6 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y)
    (hXs : ℓ.isArt X = false → ∃ x ∈ t.leafSet, ℓ.label x = X)
    (hYs : ℓ.isArt Y = false → ∃ y ∈ t.leafSet, ℓ.label y = Y) :
    let r := t.leafSet
    (ℓ.isArt X = true → ℓ.isArt Y = true →
        good ℓ t X Y + bad ℓ t X Y = gXY ℓ X Y r * cnt ℓ X r * cnt ℓ Y r) ∧
      (ℓ.isArt X = true → ℓ.isArt Y = false →
        good ℓ t X Y + bad ℓ t X Y =
          (((c0 ℓ r - 1).choose 2 : ℝ) + ((c0 ℓ r - 1 : ℕ) : ℝ) * (G1 ℓ r - cnt ℓ X r) +
            ((G1 ℓ r - cnt ℓ X r) ^ 2 - (G2 ℓ r - cnt ℓ X r ^ 2)) / 2) * cnt ℓ X r) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = true →
        good ℓ t X Y + bad ℓ t X Y =
          (((c0 ℓ r - 1).choose 2 : ℝ) + ((c0 ℓ r - 1 : ℕ) : ℝ) * (G1 ℓ r - cnt ℓ Y r) +
            ((G1 ℓ r - cnt ℓ Y r) ^ 2 - (G2 ℓ r - cnt ℓ Y r ^ 2)) / 2) * cnt ℓ Y r) ∧
      (ℓ.isArt X = false → ℓ.isArt Y = false →
        good ℓ t X Y + bad ℓ t X Y =
          ((c0 ℓ r - 2).choose 2 : ℝ) + ((c0 ℓ r - 2 : ℕ) : ℝ) * G1 ℓ r +
            (G1 ℓ r ^ 2 - G2 ℓ r) / 2) := by
  sorry

end TreeQmc
