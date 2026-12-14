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

/-! ### Algorithm 1 -/

omit [DecidableEq S] in
private theorem cor_offChild_zero (b : Bool) (v : List Bool) : offChild (b :: v) 0 = [!b] := by
  simp [offChild]

omit [DecidableEq S] in
private theorem cor_offChild_succ (b : Bool) (v : List Bool) (i : ℕ) :
    offChild (b :: v) (i + 1) = b :: offChild v i := by
  simp [offChild]

/-- The prefix of a vertex of the left subtree of the root: `g[root.right]` and the prefix in the
left subtree. -/
private theorem cor_pathSum_false (g : Finset S → ℝ) (l r : GeneTree S) (v : List Bool) :
    (GeneTree.node l r).pathSum g (false :: v) = g r.leafSet + l.pathSum g v := by
  rw [pathSum, pathSum, List.length_cons, Finset.sum_range_succ', cor_offChild_zero, add_comm]
  simp only [cor_offChild_succ, fdn_leafSetAt_node_false, Bool.not_false,
    fdn_leafSetAt_node_true, leafSetAt_nil]

/-- The prefix of a vertex of the right subtree of the root: `g[root.left]` and the prefix in the
right subtree. -/
private theorem cor_pathSum_true (g : Finset S → ℝ) (l r : GeneTree S) (v : List Bool) :
    (GeneTree.node l r).pathSum g (true :: v) = g l.leafSet + r.pathSum g v := by
  rw [pathSum, pathSum, List.length_cons, Finset.sum_range_succ', cor_offChild_zero, add_comm]
  simp only [cor_offChild_succ, fdn_leafSetAt_node_true, Bool.not_true,
    fdn_leafSetAt_node_false, leafSetAt_nil]

/-- The preorder traversal from the value `acc` at the root: `acc` plus the sum of `g` over the
subtrees off the path to `v` (Eq. 7, `p[v] = p[v.parent] + g[v.sibling]`, unrolled from the
root). -/
private theorem cor_prefixTable (g : Finset S → ℝ) :
    ∀ (t : GeneTree S) (acc : ℝ) (v : List Bool), (t.subtreeAt v).isSome →
      prefixTable g t acc v = acc + t.pathSum g v
  | t, acc, [], _ => by rw [prefixTable, pathSum_nil, add_zero]
  | .leaf _, _, _ :: _, h => by simp [subtreeAt] at h
  | .node l r, acc, false :: v, h => by
    rw [prefixTable, cor_prefixTable g l _ v h, cor_pathSum_false]
    ring
  | .node l r, acc, true :: v, h => by
    rw [prefixTable, cor_prefixTable g r _ v h, cor_pathSum_true]
    ring

/-- The postorder traversal computes, at the root of each subtree, the function `F` of the
vertices with `F[leaf] = 0` and the recurrence of Eqs. 8 and 9. -/
private theorem cor_tripletRec {c g : Finset S → ℝ} {F : List Bool → ℝ}
    (hleaf : ∀ v z, t.subtreeAt v = some (.leaf z) → F v = 0)
    (hnode : ∀ v, t.IsInternal v → F v = F (v ++ [false]) + F (v ++ [true]) +
      c (t.leafSetAt (v ++ [false])) * g (t.leafSetAt (v ++ [true])) +
      c (t.leafSetAt (v ++ [true])) * g (t.leafSetAt (v ++ [false]))) :
    ∀ (s : GeneTree S) (v : List Bool), t.subtreeAt v = some s → tripletRec c g s = F v
  | .leaf z, v, h => by rw [tripletRec, hleaf v z h]
  | .node l r, v, h => by
    have hl : t.subtreeAt (v ++ [false]) = some l := by simp [subtreeAt_append, h, subtreeAt]
    have hr : t.subtreeAt (v ++ [true]) = some r := by simp [subtreeAt_append, h, subtreeAt]
    rw [tripletRec, cor_tripletRec hleaf hnode l _ hl, cor_tripletRec hleaf hnode r _ hr,
      hnode v ⟨l, r, h⟩, leafSetAt_left h, leafSetAt_right h]

private theorem cor_tripletTable {c g : Finset S → ℝ} {F : List Bool → ℝ}
    (hleaf : ∀ v z, t.subtreeAt v = some (.leaf z) → F v = 0)
    (hnode : ∀ v, t.IsInternal v → F v = F (v ++ [false]) + F (v ++ [true]) +
      c (t.leafSetAt (v ++ [false])) * g (t.leafSetAt (v ++ [true])) +
      c (t.leafSetAt (v ++ [true])) * g (t.leafSetAt (v ++ [false])))
    (hnone : ∀ v, t.subtreeAt v = none → F v = 0) (v : List Bool) :
    tripletTable c g t v = F v := by
  unfold tripletTable
  cases h : t.subtreeAt v with
  | none => simp [hnone v h]
  | some s =>
    simp only [Option.map_some, Option.getD_some]
    exact cor_tripletRec hleaf hnode s v h

/-- `supp:alg1` (lines 1-10): the preorder traversal computes the prefixes, `p[v] = ∑` of `g` over
the subtrees off the path from the root to `v`: `p₀` for `g₀` and `p_X` for `g_X`. -/
theorem algorithm1_prefix (g : Finset S → ℝ) {v : List Bool} (hv : (t.subtreeAt v).isSome) :
    prefixTable g t 0 v = t.pathSum g v := by
  rw [cor_prefixTable g t 0 v hv, zero_add]

/-- `supp:alg1` (lines 11-23): the postorder traversal computes `f_{Y,0}` and `f_{Y,X}` ("Algorithm 1
computes `f_{Y,0}[v]` according to the following recurrence"). -/
theorem algorithm1_triplets (ht : t.leaves.Nodup) (X Y : L) (v : List Bool) :
    tripletTable (cnt ℓ Y) (gY ℓ Y) t v = fY0 ℓ t Y v ∧
      tripletTable (cnt ℓ Y) (gXY ℓ X Y) t v = fYX ℓ t Y X v :=
  ⟨cor_tripletTable (fun _ z h => (supp_equation8 ht Y).1 z h)
      (fun _ hv => (supp_equation8 ht Y).2 hv) (fun _ h => by simp [fY0, leafSetAt, h]) v,
    cor_tripletTable (fun _ z h => (supp_equation9 ht Y X).1 z h)
      (fun _ hv => (supp_equation9 ht Y X).2 hv) (fun _ h => by simp [fYX, leafSetAt, h]) v⟩

/-! ### Algorithm 2 -/

/-- `A_v[X, Y] + L_v[X, Y] + R_v[X, Y] = 0` when no leaf below `v.left` is labelled `X` or no leaf
below `v.right` is labelled `Y`: Algorithm 2 adds nothing for these. -/
private theorem cor_step_eq_zero (ht : t.leaves.Nodup) {v : List Bool} {X Y : L}
    (h : ¬ (X ∈ labelsAt ℓ t (v ++ [false]) ∧ Y ∈ labelsAt ℓ t (v ++ [true]))) :
    Av ℓ t v X Y + Lv ℓ t v X Y + Rv ℓ t v X Y = 0 := by
  rw [← Bv_eq ht, Bv, quartetsAt, Finset.sum_eq_zero, zero_div]
  intro m hm
  refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun z _ =>
    Finset.sum_eq_zero fun w _ => ?_
  exact ite_eq_right fun hc =>
    h ⟨Finset.mem_image.2 ⟨m, hm, hc.1⟩, Finset.mem_image.2 ⟨n, hn, hc.2.1⟩⟩

/-- Lines 4-21 of Algorithm 2 compute `A_v[X, Y] + L_v[X, Y] + R_v[X, Y]` for a taxon `X` below
`v.left` and `Y ≠ X` below `v.right`: by Lemma 4, its three terms are `A_v[X, Y]`, `L_v[X, Y]` and
`R_v[X, Y]`, read from the tables of Algorithm 1. -/
private theorem cor_alg2Step (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {v : List Bool}
    (hv : t.IsInternal v) {X Y : L} (hXY : X ≠ Y)
    (hX : ∃ m ∈ t.leafSetAt (v ++ [false]), ℓ.label m = X)
    (hY : ∃ n ∈ t.leafSetAt (v ++ [true]), ℓ.label n = Y) :
    alg2Step ℓ t v X Y = Av ℓ t v X Y + Lv ℓ t v X Y + Rv ℓ t v X Y := by
  obtain ⟨A1, A2, A3, A4⟩ := lemma4_A hℓ ht hv hXY hX hY
  obtain ⟨L1, L2, L3, L4⟩ := lemma4_L hℓ ht hv hXY hX hY
  obtain ⟨R1, R2, R3, R4⟩ := lemma4_R hℓ ht hv hXY hX hY
  obtain ⟨x, hx, hxX⟩ := hX
  obtain ⟨y, hy, hyY⟩ := hY
  obtain ⟨l, r, hlr⟩ := hv
  have hsome : ∀ b : Bool, (t.subtreeAt (v ++ [b])).isSome := by
    intro b
    cases b <;> simp [subtreeAt_append, hlr, subtreeAt]
  have hleaf : ∀ z ∈ t.leaves, (t.subtreeAt (t.addrOf z)).isSome := fun z hz => by
    rw [subtreeAt_addrOf hz]
    rfl
  -- the sum over the leaves of a singleton, of which there is one
  have hsum : ∀ (g : Finset S → ℝ) (b : Bool) {D : L} {d : S}, ℓ.isArt D = false →
      d ∈ t.leafSetAt (v ++ [b]) → ℓ.label d = D →
      ∑ d' ∈ t.leafSetAt (v ++ [b]) with ℓ.label d' = D,
        (prefixTable g t 0 (t.addrOf d') - prefixTable g t 0 (v ++ [b])) =
          t.pathSum g (t.addrOf d) - t.pathSum g (v ++ [b]) := by
    intro g b D d hD hd hdD
    rw [cor_filter_label_eq_singleton hℓ hD hd hdD, Finset.sum_singleton,
      algorithm1_prefix g (hleaf d (mem_leafSet.1 (leafSetAt_subset t _ hd))),
      algorithm1_prefix g (hsome b)]
  have hg : gXY ℓ X Y = gXY ℓ Y X := funext fun s => by
    unfold gXY
    ring
  unfold alg2Step
  cases hXa : ℓ.isArt X <;> cases hYa : ℓ.isArt Y <;> simp only
  · rw [A4 hXa hYa, L4 hXa hYa x hx hxX, R4 hXa hYa y hy hyY, hsum _ false hXa hx hxX,
      hsum _ true hYa hy hyY, p0, p0, p0, p0]
  · rw [A2 hXa hYa, L3 hXa hYa x hx hxX, R2 hXa hYa, hsum _ false hXa hx hxX, pY, pY,
      (algorithm1_triplets ht X Y _).1]
  · rw [A3 hXa hYa, L2 hXa hYa, R3 hXa hYa y hy hyY, hsum _ true hYa hy hyY, pY, pY,
      (algorithm1_triplets ht Y X _).1]
  · rw [A1 hXa hYa, L1 hXa hYa, R1 hXa hYa, (algorithm1_triplets ht X Y _).2,
      show tripletTable (cnt ℓ X) (gXY ℓ X Y) t (v ++ [false]) = fYX ℓ t X Y (v ++ [false]) by
        rw [hg]
        exact (algorithm1_triplets ht Y X _).2]

/-- **Theorem 4** (`supp:thm4`): "Let `T` be a binary tree, and let `X, Y` be taxa (`X ≠ Y`).
Algorithm 2 computes `B[X, Y]` correctly for `T`." -/
theorem theorem4 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    algorithm2 ℓ t X Y = bad ℓ t X Y := by
  rw [lemma5 ht hXY, algorithm2]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvi := mem_internalVertices.1 hv
  -- the iteration `(X', Y')` adds `A_v[X', Y'] + L_v[X', Y'] + R_v[X', Y']`, and nothing when a
  -- label is missing
  have hstep : ∀ X' Y' : L, X' ≠ Y' →
      (if X' ∈ labelsAt ℓ t (v ++ [false]) ∧ Y' ∈ labelsAt ℓ t (v ++ [true])
        then alg2Step ℓ t v X' Y' else 0) = Av ℓ t v X' Y' + Lv ℓ t v X' Y' + Rv ℓ t v X' Y' := by
    intro X' Y' hne
    split_ifs with h
    · obtain ⟨hX', hY'⟩ := h
      obtain ⟨m, hm, hmX⟩ := Finset.mem_image.1 hX'
      obtain ⟨n, hn, hnY⟩ := Finset.mem_image.1 hY'
      exact cor_alg2Step hℓ ht hvi hne ⟨m, hm, hmX⟩ ⟨n, hn, hnY⟩
    · exact (cor_step_eq_zero ht h).symm
  -- `B[X, Y]` receives the iteration `(X, Y)` (line 22) and the iteration `(Y, X)` (line 23)
  have hpt : ∀ X' Y' : L,
      (if X' ≠ Y' then
        (if X' = X ∧ Y' = Y then alg2Step ℓ t v X' Y' else 0) +
          (if Y' = X ∧ X' = Y then alg2Step ℓ t v X' Y' else 0)
      else 0) =
        (if X' = X ∧ Y' = Y then alg2Step ℓ t v X Y else 0) +
          (if X' = Y ∧ Y' = X then alg2Step ℓ t v Y X else 0) := by
    intro X' Y'
    by_cases h1 : X' = X ∧ Y' = Y
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hXY, Ne.symm hXY]
    · by_cases h2 : X' = Y ∧ Y' = X
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hXY, Ne.symm hXY]
      · rw [ite_eq_right h1, ite_eq_right h2]
        split_ifs <;> simp_all
  have hpair : ∀ (A B : Finset L) (X0 Y0 : L) (c : ℝ),
      ∑ X' ∈ A, ∑ Y' ∈ B, (if X' = X0 ∧ Y' = Y0 then c else 0) =
        if X0 ∈ A ∧ Y0 ∈ B then c else 0 := by
    intro A B X0 Y0 c
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun Y' _ => hpt X' Y']
  simp only [Finset.sum_add_distrib]
  rw [hpair, hpair, hstep X Y hXY, hstep Y X hXY.symm]
  ring

/-- **Theorem 5** (`supp:thm5`): "Let `T` be a binary tree, and let `X, Y` be taxa (`X ≠ Y`).
Algorithm 3 computes `G[X, Y]` correctly for `T`", from the `B` of Algorithm 2. The singletons are
taxa of the gene tree (no missing data). -/
theorem theorem5 (hℓ : ℓ.IsValid) (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y)
    (hXs : ℓ.isArt X = false → ∃ x ∈ t.leafSet, ℓ.label x = X)
    (hYs : ℓ.isArt Y = false → ∃ y ∈ t.leafSet, ℓ.label y = Y) :
    algorithm3 ℓ t (algorithm2 ℓ t) X Y = good ℓ t X Y := by
  obtain ⟨h1, h2, h3, h4⟩ := lemma6 hℓ ht hXY hXs hYs
  have hB := theorem4 hℓ ht hXY
  unfold algorithm3
  cases hXa : ℓ.isArt X <;> cases hYa : ℓ.isArt Y <;> simp only <;> rw [hB]
  · linarith [h4 hXa hYa]
  · linarith [h3 hXa hYa]
  · linarith [h2 hXa hYa]
  · linarith [h1 hXa hYa]

end TreeQmc
