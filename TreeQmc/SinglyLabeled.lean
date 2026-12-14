module

public import TreeQmc.QuartetGraph

/-!
# The bad edges of a singly labeled gene tree

Han, Molloy 2023, Methods, "Idea behind efficient quartet graph construction" and "Computing the bad
edges given a singly labeled gene tree", Fig. 6. Here every species is its own label, with
importance 1 (`Labelling.trivial`), so that `bad` and `good` count quartets.

The paper's gene tree `T` is unrooted. It is given here by a rooting (`Phylogenetics.GeneTree`),
which displays the same quartets as the unrooted tree (`GeneTree.displays_iff_displays_unroot`);
the paper itself roots `T` "arbitrarily" for Eqs. 6-10. Deleting the path between the leaves `x`
and `y` leaves the subtrees `GeneTree.pathForest t x y`, in order from `x` to `y`.

* `main_path_partition`: every other leaf is in exactly one of these subtrees;
  `main_path`: for `w` in the `i`-th and `z` in the `j`-th, `T` displays `x, w | z, y` if `i < j`,
  `x, y | w, z` if `i = j` and `x, z | w, y` if `i > j`; `main_siblings_iff`: `x, y` are siblings
  exactly when `w, z` are in the same subtree.
* `main_bad_sum`: `B[X, Y] = ∑_i C(|t_i|, 2)`.
* `main_good_from_bad`: `G[X, Y] = C(n - 2, 2) - B[X, Y]`.
* `equation6`: `B[X, Y] = A[X, Y] + L[X, Y] + R[X, Y]`, with `A`, `L`, `R` given by Eqs. 8-10,
  from `c[v]` and the prefixes `p[v]` (Eq. 7, `equation7`).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

variable {S : Type*} [DecidableEq S] {t : GeneTree S}

/-- `c[v]`: the number of taxa below the vertex `v`. -/
def leafCount (t : GeneTree S) (v : List Bool) : ℕ := (t.leafSetAt v).card

/-- `p[v]` (Eq. 7): the number of ways to select two taxa from the same subtree, over the subtrees
off the path from the root to `v`. -/
def prefixCount (t : GeneTree S) (v : List Bool) : ℝ :=
  t.pathSum (fun s => ((s.card.choose 2 : ℕ) : ℝ)) v

/-- `main:path` (partition): deleting the path between the distinct leaves `x` and `y` leaves
subtrees whose leaves are the other leaves, each in exactly one of them. -/
theorem main_path_partition (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    (∀ z ∈ t.leaves, z ≠ x → z ≠ y →
        ∃! i : Fin (t.pathForest x y).length, z ∈ (t.pathForest x y)[i]) ∧
      ∀ F ∈ t.pathForest x y, x ∉ F ∧ y ∉ F ∧ F.Nonempty ∧ F ⊆ t.leafSet := by
  sorry

/-- **`main:path`.** "Let `w` and `z` be two leaves of subtrees `t_i` and `t_j`, respectively. Then,
`T` displays quartet `x, w | z, y` for `i < j`, quartet `x, y | w, z` for `i = j`, and quartet
`x, z | w, y` for `i > j`." -/
theorem main_path (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (hxy : x ≠ y) {i j : Fin (t.pathForest x y).length} {w z : S}
    (hw : w ∈ (t.pathForest x y)[i]) (hz : z ∈ (t.pathForest x y)[j]) (hwz : w ≠ z) :
    (i < j → t.Displays x w z y) ∧ (i = j → t.Displays x y w z) ∧
      (j < i → t.Displays x z w y) := by
  sorry

/-- `main:path`: "`x, y` are siblings if and only if leaves `w, z` are in the same subtree off the
path from `x` to `y`". -/
theorem main_siblings_iff (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) {w z : S} (hw : w ∈ t.leaves) (hz : z ∈ t.leaves)
    (hwx : w ≠ x) (hwy : w ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hwz : w ≠ z) :
    t.Displays x y w z ↔ ∃ F ∈ t.pathForest x y, w ∈ F ∧ z ∈ F := by
  sorry

/-- **`main:bad-sum`.** "It follows that `B[X, Y]` can be computed by considering all ways of
selecting two other leaves from the same subtree for all subtrees on the path from `x` to `y`":
`B[X, Y] = ∑_i C(|t_i|, 2)`. -/
theorem main_bad_sum (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (hxy : x ≠ y) :
    bad (Labelling.trivial S) t x y =
      ((t.pathForest x y).map fun F => ((F.card.choose 2 : ℕ) : ℝ)).sum := by
  sorry

/-- **`main:good-from-bad`.** "We can easily compute the weight of the good edges if given the
weight of the bad edges by applying `G[X, Y] = C(n - 2, 2) - B[X, Y]`", for a gene tree with `n`
leaves. -/
theorem main_good_from_bad (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    good (Labelling.trivial S) t x y =
      (((t.leafSet.card - 2).choose 2 : ℕ) : ℝ) - bad (Labelling.trivial S) t x y := by
  sorry

/-- **Eq. 7** (`eq:7`): `p[v] = p[v.parent] + C(c[v.sibling], 2)`, after initializing `p[root] = 0`. -/
theorem equation7 (t : GeneTree S) (v : List Bool) (b : Bool) :
    prefixCount t [] = 0 ∧
      prefixCount t (v ++ [b]) = prefixCount t v + ((leafCount t (v ++ [!b])).choose 2 : ℕ) := by
  sorry

/-- **Eqs. 9 and 10** (`eq:9`): the number of ways of selecting two leaves from the same subtree, over the
subtrees off the path from `lca(x, y)` to the leaf `x` in its left subtree, is
`L[X, Y] = p[x] - p[lca(x, y).left]` (and the same on the right, for `R[X, Y]`). -/
theorem equation9 (ht : t.leaves.Nodup) {a : List Bool} {x : S} (hx : x ∈ t.leafSetAt a) :
    ∑ u ∈ offPath a (t.addrOf x), ((leafCount t u).choose 2 : ℝ) =
      prefixCount t (t.addrOf x) - prefixCount t a := by
  sorry

/-- **Eqs. 6, 8, 9 and 10** (`eq:6`). After rooting `T` arbitrarily, with `x` below the left child of
`lca(x, y)`: `B[X, Y] = A[X, Y] + L[X, Y] + R[X, Y]`, where `A[X, Y] = C(n - c[lca(x, y)], 2)`
counts the pairs above `lca(x, y)` (Eq. 8), `L[X, Y] = p[x] - p[lca(x, y).left]` (Eq. 9) and
`R[X, Y] = p[y] - p[lca(x, y).right]` (Eq. 10). -/
theorem equation6 (ht : t.leaves.Nodup) {x y : S} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (hxy : x ≠ y) (hleft : x ∈ t.leafSetAt (t.lca x y ++ [false])) :
    bad (Labelling.trivial S) t x y =
      ((t.leafSet.card - leafCount t (t.lca x y)).choose 2 : ℝ) +
        (prefixCount t (t.addrOf x) - prefixCount t (t.lca x y ++ [false])) +
        (prefixCount t (t.addrOf y) - prefixCount t (t.lca x y ++ [true])) := by
  sorry

end TreeQmc
