module

public import Phylogenetics.Tree.GeneTree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Infix

/-!
# Vertices of a rooted binary gene tree

A vertex of a rooted binary gene tree (`Phylogenetics.GeneTree`) is given by the path from the
root to it: the list of the turns taken, `false` to the left child and `true` to the right child.
On these, TREE-QMC's algorithm (Han, Molloy 2023, Methods; Supplemental Materials, Section 5) uses:

* `subtreeAt t v`, the subtree below the vertex `v`, and `leafSetAt t v`, the taxa at its leaves,
  `L(v)`; `leafSetAbove t v`, the taxa at the other leaves, those of "the subtree above `v`";
* `v ++ [false]`, `v ++ [true]`: `v.left`, `v.right`; `internalVertices t`: `V(T)`;
* `addrOf t x`: the vertex of the leaf labelled `x`; `lca t x y`: their lowest common ancestor;
* `pathSum t g v`: the sum of `g` over the subtrees off the path from the root to `v` (the
  "prefix" `p[v]` of Eq. 7, for any function `g` of the leaf sets); `offPath a u`: the roots of
  the subtrees adjacent to the path from `a` down to `u`, the set `P(a, u)` of the supplement;
* `pathForest t x y`: the leaf sets of the subtrees left by deleting the path between the
  leaves `x` and `y`, in order from `x` to `y`;
* `height t`.

The gene trees of the paper have distinct leaf labels, `t.leaves.Nodup`; the lemmas assume it
where they need it.
-/

@[expose] public section

namespace Phylogenetics.GeneTree

open Finset

variable {X : Type*}

/-- The subtree of `t` below the vertex reached from the root by the turns `v` (`false` to the
left child, `true` to the right child); `none` when `v` leads out of the tree. -/
def subtreeAt : GeneTree X → List Bool → Option (GeneTree X)
  | t, [] => some t
  | leaf _, _ :: _ => none
  | node l _, false :: v => subtreeAt l v
  | node _ r, true :: v => subtreeAt r v

/-- `v` is an internal vertex of `t`: the subtree below it is a node. -/
def IsInternal (t : GeneTree X) (v : List Bool) : Prop :=
  ∃ l r, t.subtreeAt v = some (node l r)

/-- The internal vertices `V(T)` of `t`, by their paths from the root. -/
def internalVertices : GeneTree X → Finset (List Bool)
  | leaf _ => ∅
  | node l r => insert [] (l.internalVertices.map ⟨(false :: ·), List.cons_injective⟩ ∪
      r.internalVertices.map ⟨(true :: ·), List.cons_injective⟩)

/-- The height of a rooted binary tree: the largest number of edges on a path from the root to a
leaf. -/
def height : GeneTree X → ℕ
  | leaf _ => 0
  | node l r => max l.height r.height + 1

/-- The sibling of a vertex other than the root: the other child of its parent. -/
def sibling (v : List Bool) : List Bool :=
  match v.getLast? with
  | some b => v.dropLast ++ [!b]
  | none => []

/-- The child of the vertex `v.take i` that is not on the path to `v`, for `i < v.length`: the
root of the subtree adjacent to that path at its `i`-th vertex. -/
def offChild (v : List Bool) (i : ℕ) : List Bool := v.take i ++ [!v.getD i false]

/-- `P(a, u)`: the roots of the subtrees adjacent to the path from the vertex `a` down to the
vertex `u` below it, other than those adjacent at or above `a`: the siblings of the vertices of
the path strictly below `a`. -/
def offPath (a u : List Bool) : Finset (List Bool) :=
  ((range u.length).filter (a.length ≤ ·)).image (offChild u)

/-- The longest common prefix of two lists of turns. -/
def commonPrefix : List Bool → List Bool → List Bool
  | b :: u, c :: w => if b = c then b :: commonPrefix u w else []
  | _, _ => []

variable [DecidableEq X]

/-- `L(v)`: the taxa at the leaves below the vertex `v` of `t`; empty if `v` is not a vertex. -/
def leafSetAt (t : GeneTree X) (v : List Bool) : Finset X :=
  ((t.subtreeAt v).map leafSet).getD ∅

/-- The taxa at the leaves of `t` that are not below `v`: those of the subtree "above" `v`,
`v.above` in the paper. -/
def leafSetAbove (t : GeneTree X) (v : List Bool) : Finset X := t.leafSet \ t.leafSetAt v

/-- The vertex of the leaf labelled `x`: the path from the root to the leftmost leaf labelled `x`,
the only one when the leaf labels are distinct. -/
def addrOf : GeneTree X → X → List Bool
  | leaf _, _ => []
  | node l r, x => if x ∈ l.leaves then false :: l.addrOf x else true :: r.addrOf x

/-- `lca(x, y)`: the lowest common ancestor of the leaves labelled `x` and `y`, the longest common
prefix of their paths from the root. -/
def lca (t : GeneTree X) (x y : X) : List Bool := commonPrefix (t.addrOf x) (t.addrOf y)

/-- The "prefix" `p[v]` of the vertex `v` for a function `g` of the leaf sets of the vertices (Han,
Molloy 2023, Eq. 7, with `g = C(c[·], 2)`; Eq. 12 and the supplement's `p_Y` with the modified
binomial coefficients): the sum of `g` over the subtrees off the path from the root to `v`, the
siblings of the vertices of the path other than the root. -/
def pathSum {R : Type*} [AddCommMonoid R] (t : GeneTree X) (g : Finset X → R) (v : List Bool) :
    R :=
  ∑ i ∈ range v.length, g (t.leafSetAt (offChild v i))

/-- The leaf sets of the subtrees left by deleting the path between the leaves labelled `x` and
`y`, with its vertices (Han, Molloy 2023, Methods, "Idea behind efficient quartet graph
construction", Fig. 6A), in order from `x` to `y`: those hanging off the path between `x` and
`lca(x, y)`, from `x` upwards; the subtree above `lca(x, y)` if it has leaves (it has none when
`lca(x, y)` is the root, which is then not a vertex of the unrooted tree); those hanging off the
path between `lca(x, y)` and `y`, downwards. -/
def pathForest (t : GeneTree X) (x y : X) : List (Finset X) :=
  let v := t.lca x y
  let ax := t.addrOf x
  let ay := t.addrOf y
  ((List.range' (v.length + 1) (ax.length - (v.length + 1))).reverse.map
      fun i => t.leafSetAt (offChild ax i)) ++
    (if t.leafSetAbove v = ∅ then [] else [t.leafSetAbove v]) ++
    ((List.range' (v.length + 1) (ay.length - (v.length + 1))).map
      fun i => t.leafSetAt (offChild ay i))

/-! ### Vertices and the leaves below them -/

/-- The subtree below the end of a path followed from a vertex. -/
theorem subtreeAt_append (t : GeneTree X) (u w : List Bool) :
    t.subtreeAt (u ++ w) = (t.subtreeAt u).bind (·.subtreeAt w) := by
  sorry

/-- The children of an internal vertex are the vertices of its two subtrees. -/
theorem leafSetAt_left {t l r : GeneTree X} {v : List Bool}
    (h : t.subtreeAt v = some (node l r)) : t.leafSetAt (v ++ [false]) = l.leafSet := by
  sorry

theorem leafSetAt_right {t l r : GeneTree X} {v : List Bool}
    (h : t.subtreeAt v = some (node l r)) : t.leafSetAt (v ++ [true]) = r.leafSet := by
  sorry

/-- The leaves below an internal vertex are those below its two children, disjoint when the leaf
labels are distinct. -/
theorem leafSetAt_eq_union {t : GeneTree X} {v : List Bool} (hv : t.IsInternal v) :
    t.leafSetAt v = t.leafSetAt (v ++ [false]) ∪ t.leafSetAt (v ++ [true]) := by
  sorry

theorem disjoint_leafSetAt_children {t : GeneTree X} (ht : t.leaves.Nodup) (v : List Bool) :
    Disjoint (t.leafSetAt (v ++ [false])) (t.leafSetAt (v ++ [true])) := by
  sorry

theorem leafSetAt_nil (t : GeneTree X) : t.leafSetAt [] = t.leafSet := by
  sorry

theorem leafSetAt_subset (t : GeneTree X) (v : List Bool) : t.leafSetAt v ⊆ t.leafSet := by
  sorry

theorem mem_internalVertices {t : GeneTree X} {v : List Bool} :
    v ∈ t.internalVertices ↔ t.IsInternal v := by
  sorry

/-- In a tree with distinct leaf labels, a taxon is below `v` exactly when `v` is on the path
from the root to its leaf. -/
theorem mem_leafSetAt_iff {t : GeneTree X} (ht : t.leaves.Nodup) {v : List Bool} {x : X} :
    x ∈ t.leafSetAt v ↔ x ∈ t.leaves ∧ v <+: t.addrOf x := by
  sorry

/-- The path `addrOf t x` leads to the leaf labelled `x`. -/
theorem subtreeAt_addrOf {t : GeneTree X} {x : X} (hx : x ∈ t.leaves) :
    t.subtreeAt (t.addrOf x) = some (leaf x) := by
  sorry

/-- The number of internal vertices is one less than the number of leaves. -/
theorem card_internalVertices (t : GeneTree X) :
    t.internalVertices.card + 1 = t.leaves.length := by
  sorry

/-- A path from the root to a leaf has at most `height t` turns. -/
theorem length_addrOf_le {t : GeneTree X} {x : X} : (t.addrOf x).length ≤ t.height := by
  sorry

/-- The height is less than the number of leaves. -/
theorem height_lt_length_leaves (t : GeneTree X) : t.height < t.leaves.length := by
  sorry

/-! ### The lowest common ancestor -/

/-- Two distinct leaves of a tree with distinct leaf labels have an internal lowest common
ancestor, with one of them below each of its children. -/
theorem lca_spec {t : GeneTree X} (ht : t.leaves.Nodup) {x y : X} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    t.IsInternal (t.lca x y) ∧ ∃ b : Bool,
      x ∈ t.leafSetAt (t.lca x y ++ [b]) ∧ y ∈ t.leafSetAt (t.lca x y ++ [!b]) := by
  sorry

/-- The lowest common ancestor is the internal vertex with `x` below one child and `y` below the
other. -/
theorem lca_eq_of_mem {t : GeneTree X} (ht : t.leaves.Nodup) {x y : X} {v : List Bool} {b : Bool}
    (hx : x ∈ t.leafSetAt (v ++ [b])) (hy : y ∈ t.leafSetAt (v ++ [!b])) : t.lca x y = v := by
  sorry

/-! ### Sums along paths -/

/-- **Eq. 7**, for any function `g` of the leaf sets: `p[root] = 0`. -/
theorem pathSum_nil {R : Type*} [AddCommMonoid R] (t : GeneTree X) (g : Finset X → R) :
    t.pathSum g [] = 0 := by
  simp [pathSum]

/-- **Eq. 7**, for any function `g` of the leaf sets: `p[v] = p[v.parent] + g[v.sibling]`. -/
theorem pathSum_append_singleton {R : Type*} [AddCommMonoid R] (t : GeneTree X)
    (g : Finset X → R) (v : List Bool) (b : Bool) :
    t.pathSum g (v ++ [b]) = t.pathSum g v + g (t.leafSetAt (v ++ [!b])) := by
  sorry

/-- The difference of the prefixes of a vertex `u` and of a vertex `a` on the path to it is the sum
of `g` over the subtrees adjacent to the path from `a` down to `u`, `P(a, u)`. -/
theorem pathSum_sub_pathSum {R : Type*} [AddCommGroup R] (t : GeneTree X) (g : Finset X → R)
    {a u : List Bool} (hau : a <+: u) :
    t.pathSum g u - t.pathSum g a = ∑ w ∈ offPath a u, g (t.leafSetAt w) := by
  sorry

end Phylogenetics.GeneTree
