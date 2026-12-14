module

public import TreeQmc.Foundations.Vertices
public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.AstralDP

/-!
# Quartets displayed by a rooted binary gene tree

What TREE-QMC's counting rests on (Han, Molloy 2023, Methods; Supplemental Materials, Lemmas 4 and
5), for a gene tree with distinct leaf labels:

* the symmetries of `Displays` (`displays_swap_left`, `displays_swap_right`, `displays_swap`);
* `displays_trichotomy`: on four distinct leaves, exactly one of the three quartet trees is
  displayed (the gene trees are binary);
* `displays_iff_of_lca`: for leaves `m` below `v.left` and `n` below `v.right`, so that
  `lca(m, n) = v`, the gene tree displays `m, n | z, w` exactly when `z` and `w` are both above
  `v`, or both in one subtree adjacent to the path from `v.left` down to `m`, or both in one
  adjacent to the path from `v.right` down to `n`;
* the bridge to unrooted trees: a gene tree whose leaves are all the taxa, rooted anywhere,
  displays the same quartets as the unrooted tree of its clusters
  (`displays_iff_displays_unroot`), which is binary (`isBinaryTree_unroot_clusters`). So an
  unrooted binary gene tree is represented by any of its rootings, as the paper does ("after
  rooting `T` arbitrarily").
-/

@[expose] public section

namespace Phylogenetics.GeneTree

open Finset

variable {X : Type*} [DecidableEq X] {t : GeneTree X}

/-! ### Symmetries -/

theorem displays_swap_left {a b c e : X} : t.Displays a b c e ↔ t.Displays b a c e := by
  sorry

theorem displays_swap_right {a b c e : X} : t.Displays a b c e ↔ t.Displays a b e c := by
  sorry

theorem displays_swap {a b c e : X} : t.Displays a b c e ↔ t.Displays c e a b := by
  sorry

/-- A displayed quartet is on four leaves of the tree. -/
theorem mem_leaves_of_displays {a b c e : X} (h : t.Displays a b c e) :
    a ∈ t.leaves ∧ b ∈ t.leaves ∧ c ∈ t.leaves ∧ e ∈ t.leaves := by
  sorry

/-- A displayed quartet is on four distinct taxa. -/
theorem card_eq_four_of_displays {a b c e : X} (h : t.Displays a b c e) :
    ({a, b, c, e} : Finset X).card = 4 := by
  sorry

/-! ### Exactly one quartet tree on four leaves -/

/-- **A rooted binary gene tree resolves every quartet of its leaves.** On four distinct leaves of a
gene tree with distinct leaf labels, exactly one of the three quartet trees is displayed. -/
theorem displays_trichotomy (ht : t.leaves.Nodup) {a b c e : X} (ha : a ∈ t.leaves)
    (hb : b ∈ t.leaves) (hc : c ∈ t.leaves) (he : e ∈ t.leaves)
    (h4 : ({a, b, c, e} : Finset X).card = 4) :
    (t.Displays a b c e ∨ t.Displays a c b e ∨ t.Displays a e b c) ∧
      ¬ (t.Displays a b c e ∧ t.Displays a c b e) ∧
      ¬ (t.Displays a b c e ∧ t.Displays a e b c) ∧
      ¬ (t.Displays a c b e ∧ t.Displays a e b c) := by
  sorry

/-! ### The quartets with a given lowest common ancestor of a cherry -/

/-- **The quartets `m, n | z, w` with `lca(m, n) = v`.** With `m` below `v.left` and `n` below
`v.right`, the gene tree displays `m, n | z, w` exactly when `z` and `w` are both above `v`, or both
below one root of a subtree adjacent to the path from `v.left` down to `m`, or both below one
adjacent to the path from `v.right` down to `n`. (Supplemental Materials, proofs of Lemmas 4 and 5;
main text, "x, y are siblings if and only if leaves w, z are in the same subtree off the path from
x to y".) -/
theorem displays_iff_of_lca (ht : t.leaves.Nodup) {v : List Bool} {m n z w : X}
    (hm : m ∈ t.leafSetAt (v ++ [false])) (hn : n ∈ t.leafSetAt (v ++ [true]))
    (hz : z ∈ t.leaves) (hw : w ∈ t.leaves) (hzm : z ≠ m) (hzn : z ≠ n) (hwm : w ≠ m)
    (hwn : w ≠ n) (hzw : z ≠ w) :
    t.Displays m n z w ↔
      (z ∈ t.leafSetAbove v ∧ w ∈ t.leafSetAbove v) ∨
        (∃ u ∈ offPath (v ++ [false]) (t.addrOf m), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u) ∨
        (∃ u ∈ offPath (v ++ [true]) (t.addrOf n), z ∈ t.leafSetAt u ∧ w ∈ t.leafSetAt u) := by
  sorry

/-- The subtrees adjacent to the path from `v.left` down to the leaf `m` have their leaves below
`v.left`, disjoint from each other and from `m`. -/
theorem leafSetAt_offPath_subset (ht : t.leaves.Nodup) {a : List Bool} {m : X}
    (hm : m ∈ t.leafSetAt a) {u : List Bool} (hu : u ∈ offPath a (t.addrOf m)) :
    t.leafSetAt u ⊆ t.leafSetAt a ∧ m ∉ t.leafSetAt u := by
  sorry

theorem disjoint_leafSetAt_offPath (ht : t.leaves.Nodup) {a : List Bool} {m : X}
    (hm : m ∈ t.leafSetAt a) {u u' : List Bool} (hu : u ∈ offPath a (t.addrOf m))
    (hu' : u' ∈ offPath a (t.addrOf m)) (huu' : u ≠ u') :
    Disjoint (t.leafSetAt u) (t.leafSetAt u') := by
  sorry

/-- The leaves below `a` other than `m` are those of the subtrees adjacent to the path from `a`
down to `m`. -/
theorem leafSetAt_erase_eq_biUnion (ht : t.leaves.Nodup) {a : List Bool} {m : X}
    (hm : m ∈ t.leafSetAt a) :
    (t.leafSetAt a).erase m = (offPath a (t.addrOf m)).biUnion t.leafSetAt := by
  sorry

/-! ### Unrooted gene trees -/

/-- The clusters of a gene tree whose leaves are all the taxa, each once, form a hierarchy. -/
theorem isHierarchy_clusters [Fintype X] (ht : t.leaves.Nodup) (hu : t.leafSet = univ) :
    IsHierarchy t.clusters := by
  sorry

/-- The unrooted tree of a gene tree whose leaves are all the taxa, each once, is binary. -/
theorem isBinaryTree_unroot_clusters [Fintype X] (ht : t.leaves.Nodup) (hu : t.leafSet = univ) :
    IsBinaryTree (unroot t.clusters) := by
  sorry

/-- **Rooting does not change the quartets.** A gene tree whose leaves are all the taxa, each once,
displays `ab|ce` exactly when the unrooted tree of its clusters does. -/
theorem displays_iff_displays_unroot [Fintype X] (ht : t.leaves.Nodup) (hu : t.leafSet = univ)
    {a b c e : X} (h4 : ({a, b, c, e} : Finset X).card = 4) :
    t.Displays a b c e ↔ Phylogenetics.Displays (unroot t.clusters) (quartetTree a b c e h4) := by
  sorry

end Phylogenetics.GeneTree
