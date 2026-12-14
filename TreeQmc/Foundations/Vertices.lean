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

omit [DecidableEq X] in
/-- The subtree below the end of a path followed from a vertex. -/
theorem subtreeAt_append (t : GeneTree X) (u w : List Bool) :
    t.subtreeAt (u ++ w) = (t.subtreeAt u).bind (·.subtreeAt w) := by
  induction u generalizing t with
  | nil => simp [subtreeAt]
  | cons b u ih =>
    cases t with
    | leaf x => simp [subtreeAt]
    | node l r => cases b <;> simp [subtreeAt, ih]

omit [DecidableEq X] in
/-- The leaves of the subtree below a vertex are a block of consecutive leaves of the tree. -/
theorem fdn_leaves_infix_of_subtreeAt {t s : GeneTree X} {v : List Bool}
    (h : t.subtreeAt v = some s) : s.leaves <:+: t.leaves := by
  induction v generalizing t with
  | nil =>
    simp only [subtreeAt, Option.some.injEq] at h
    subst h
    exact List.infix_refl _
  | cons b v ih =>
    cases t with
    | leaf x => simp [subtreeAt] at h
    | node l r =>
      cases b
      · exact (ih h).trans (List.prefix_append _ _).isInfix
      · exact (ih h).trans (List.suffix_append _ _).isInfix

/-- The leaves below a vertex of the left subtree of the root are those below it in that
subtree. -/
theorem fdn_leafSetAt_node_false (l r : GeneTree X) (v : List Bool) :
    (node l r).leafSetAt (false :: v) = l.leafSetAt v := rfl

/-- The leaves below a vertex of the right subtree of the root are those below it in that
subtree. -/
theorem fdn_leafSetAt_node_true (l r : GeneTree X) (v : List Bool) :
    (node l r).leafSetAt (true :: v) = r.leafSetAt v := rfl

/-- A taxon is below `v` exactly when `v` is a vertex whose subtree has a leaf labelled by it. -/
theorem fdn_mem_leafSetAt {t : GeneTree X} {v : List Bool} {x : X} :
    x ∈ t.leafSetAt v ↔ ∃ s, t.subtreeAt v = some s ∧ x ∈ s.leaves := by
  unfold leafSetAt
  cases t.subtreeAt v <;> simp

/-- The children of an internal vertex are the vertices of its two subtrees. -/
theorem leafSetAt_left {t l r : GeneTree X} {v : List Bool}
    (h : t.subtreeAt v = some (node l r)) : t.leafSetAt (v ++ [false]) = l.leafSet := by
  simp [leafSetAt, subtreeAt_append, h, subtreeAt]

theorem leafSetAt_right {t l r : GeneTree X} {v : List Bool}
    (h : t.subtreeAt v = some (node l r)) : t.leafSetAt (v ++ [true]) = r.leafSet := by
  simp [leafSetAt, subtreeAt_append, h, subtreeAt]

/-- The leaves below an internal vertex are those below its two children, disjoint when the leaf
labels are distinct. -/
theorem leafSetAt_eq_union {t : GeneTree X} {v : List Bool} (hv : t.IsInternal v) :
    t.leafSetAt v = t.leafSetAt (v ++ [false]) ∪ t.leafSetAt (v ++ [true]) := by
  obtain ⟨l, r, h⟩ := hv
  rw [leafSetAt_left h, leafSetAt_right h, ← leafSet_node]
  simp [leafSetAt, h]

theorem disjoint_leafSetAt_children {t : GeneTree X} (ht : t.leaves.Nodup) (v : List Bool) :
    Disjoint (t.leafSetAt (v ++ [false])) (t.leafSetAt (v ++ [true])) := by
  rcases h : t.subtreeAt v with _ | s
  · simp [leafSetAt, subtreeAt_append, h]
  · cases s with
    | leaf x => simp [leafSetAt, subtreeAt_append, h, subtreeAt]
    | node l r =>
      rw [leafSetAt_left h, leafSetAt_right h, Finset.disjoint_left]
      have hn := ht.sublist (fdn_leaves_infix_of_subtreeAt h).sublist
      simp only [leaves, List.nodup_append] at hn
      intro x hxl hxr
      exact hn.2.2 x (mem_leafSet.1 hxl) x (mem_leafSet.1 hxr) rfl

theorem leafSetAt_nil (t : GeneTree X) : t.leafSetAt [] = t.leafSet := by
  simp [leafSetAt, subtreeAt]

theorem leafSetAt_subset (t : GeneTree X) (v : List Bool) : t.leafSetAt v ⊆ t.leafSet := by
  intro x hx
  obtain ⟨s, h, hx⟩ := fdn_mem_leafSetAt.1 hx
  exact mem_leafSet.2 ((fdn_leaves_infix_of_subtreeAt h).subset hx)

/-- The leaves below a vertex include those below every vertex under it. -/
theorem fdn_leafSetAt_subset_of_prefix (t : GeneTree X) {u w : List Bool} (h : u <+: w) :
    t.leafSetAt w ⊆ t.leafSetAt u := by
  obtain ⟨d, rfl⟩ := h
  intro x hx
  obtain ⟨s, hs, hx⟩ := fdn_mem_leafSetAt.1 hx
  rw [subtreeAt_append] at hs
  rcases hu : t.subtreeAt u with _ | s'
  · simp [hu] at hs
  · rw [hu, Option.bind_some] at hs
    exact fdn_mem_leafSetAt.2 ⟨s', hu, (fdn_leaves_infix_of_subtreeAt hs).subset hx⟩

omit [DecidableEq X] in
theorem mem_internalVertices {t : GeneTree X} {v : List Bool} :
    v ∈ t.internalVertices ↔ t.IsInternal v := by
  induction t generalizing v with
  | leaf x =>
    simp only [internalVertices, Finset.notMem_empty, false_iff]
    rintro ⟨l, r, h⟩
    cases v <;> simp [subtreeAt] at h
  | node l r ihl ihr =>
    cases v with
    | nil => simp [internalVertices, IsInternal, subtreeAt]
    | cons b v =>
      cases b
      · simp [internalVertices, ihl]
        exact Iff.rfl
      · simp [internalVertices, ihr]
        exact Iff.rfl

/-- In a tree with distinct leaf labels, a taxon is below `v` exactly when `v` is on the path
from the root to its leaf. -/
theorem mem_leafSetAt_iff {t : GeneTree X} (ht : t.leaves.Nodup) {v : List Bool} {x : X} :
    x ∈ t.leafSetAt v ↔ x ∈ t.leaves ∧ v <+: t.addrOf x := by
  induction t generalizing v with
  | leaf y =>
    cases v with
    | nil => simp [leafSetAt, subtreeAt, leafSet_leaf, leaves, addrOf]
    | cons b v => simp [leafSetAt, subtreeAt, addrOf]
  | node l r ihl ihr =>
    simp only [leaves, List.nodup_append] at ht
    obtain ⟨hl, hr, hlr⟩ := ht
    cases v with
    | nil => simp [leafSetAt_nil]
    | cons b v =>
      cases b
      · rw [fdn_leafSetAt_node_false, ihl hl]
        by_cases hx : x ∈ l.leaves
        · simp [addrOf, hx, leaves]
        · simp [addrOf, hx, leaves]
      · rw [fdn_leafSetAt_node_true, ihr hr]
        by_cases hx : x ∈ l.leaves
        · have hxr : x ∉ r.leaves := fun h => hlr x hx x h rfl
          simp [addrOf, hx, hxr, leaves]
        · simp [addrOf, hx, leaves]

/-- The path `addrOf t x` leads to the leaf labelled `x`. -/
theorem subtreeAt_addrOf {t : GeneTree X} {x : X} (hx : x ∈ t.leaves) :
    t.subtreeAt (t.addrOf x) = some (leaf x) := by
  induction t with
  | leaf y =>
    simp only [leaves, List.mem_singleton] at hx
    subst hx
    simp [addrOf, subtreeAt]
  | node l r ihl ihr =>
    by_cases h : x ∈ l.leaves
    · simp [addrOf, h, subtreeAt, ihl h]
    · have hxr : x ∈ r.leaves := by simpa [leaves, h] using hx
      simp [addrOf, h, subtreeAt, ihr hxr]

omit [DecidableEq X] in
/-- The number of internal vertices is one less than the number of leaves. -/
theorem card_internalVertices (t : GeneTree X) :
    t.internalVertices.card + 1 = t.leaves.length := by
  induction t with
  | leaf x => simp [internalVertices, leaves]
  | node l r ihl ihr =>
    rw [internalVertices, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
      Finset.card_map, Finset.card_map]
    · simp only [leaves, List.length_append]
      omega
    · rw [Finset.disjoint_left]
      simp
    · simp

/-- A path from the root to a leaf has at most `height t` turns. -/
theorem length_addrOf_le {t : GeneTree X} {x : X} : (t.addrOf x).length ≤ t.height := by
  induction t with
  | leaf y => simp [addrOf, height]
  | node l r ihl ihr =>
    unfold addrOf height
    split_ifs <;> simp <;> omega

omit [DecidableEq X] in
/-- The height is less than the number of leaves. -/
theorem height_lt_length_leaves (t : GeneTree X) : t.height < t.leaves.length := by
  induction t with
  | leaf y => simp [height, leaves]
  | node l r ihl ihr =>
    have := l.one_le_length_leaves
    have := r.one_le_length_leaves
    simp only [height, leaves, List.length_append]
    omega

/-! ### The lowest common ancestor -/

/-- The longest common prefix of two paths is a prefix of the first. -/
theorem fdn_commonPrefix_prefix_left : ∀ u w : List Bool, commonPrefix u w <+: u
  | [], _ => by simp [commonPrefix]
  | _ :: _, [] => by simp [commonPrefix]
  | b :: u, c :: w => by
    simp only [commonPrefix]
    split_ifs
    · exact List.cons_prefix_cons.2 ⟨rfl, fdn_commonPrefix_prefix_left u w⟩
    · exact List.nil_prefix

/-- The longest common prefix of two paths is a prefix of the second. -/
theorem fdn_commonPrefix_prefix_right : ∀ u w : List Bool, commonPrefix u w <+: w
  | [], _ => by simp [commonPrefix]
  | _ :: _, [] => by simp [commonPrefix]
  | b :: u, c :: w => by
    simp only [commonPrefix]
    split_ifs with h
    · exact List.cons_prefix_cons.2 ⟨h, fdn_commonPrefix_prefix_right u w⟩
    · exact List.nil_prefix

/-- `commonPrefix u w` is the longest common prefix: every common prefix is a prefix of it. -/
theorem fdn_prefix_commonPrefix : ∀ {p u w : List Bool}, p <+: u → p <+: w →
    p <+: commonPrefix u w
  | [], _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, hu, _ => absurd hu (by simp)
  | _ :: _, _ :: _, [], _, hw => absurd hw (by simp)
  | a :: p, b :: u, c :: w, hu, hw => by
    rw [List.cons_prefix_cons] at hu hw
    obtain ⟨rfl, hu⟩ := hu
    obtain ⟨rfl, hw⟩ := hw
    simp only [commonPrefix, ite_true]
    exact List.cons_prefix_cons.2 ⟨rfl, fdn_prefix_commonPrefix hu hw⟩

/-- Two paths that agree up to `v` and then turn apart have `v` as their longest common prefix. -/
theorem fdn_commonPrefix_append_cons : ∀ (v : List Bool) (b : Bool) (s s' : List Bool),
    commonPrefix (v ++ b :: s) (v ++ (!b) :: s') = v
  | [], b, s, s' => by cases b <;> simp [commonPrefix]
  | a :: v, b, s, s' => by simp [commonPrefix, fdn_commonPrefix_append_cons v b s s']

/-- Two distinct leaves of a tree with distinct leaf labels have an internal lowest common
ancestor, with one of them below each of its children. -/
theorem lca_spec {t : GeneTree X} (ht : t.leaves.Nodup) {x y : X} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) (hxy : x ≠ y) :
    t.IsInternal (t.lca x y) ∧ ∃ b : Bool,
      x ∈ t.leafSetAt (t.lca x y ++ [b]) ∧ y ∈ t.leafSetAt (t.lca x y ++ [!b]) := by
  induction t with
  | leaf z =>
    simp only [leaves, List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | node l r ihl ihr =>
    simp only [leaves, List.nodup_append] at ht
    obtain ⟨hl, hr, hlr⟩ := ht
    simp only [leaves, List.mem_append] at hx hy
    by_cases hxl : x ∈ l.leaves <;> by_cases hyl : y ∈ l.leaves
    · have hv : (node l r).lca x y = false :: l.lca x y := by
        simp [lca, addrOf, hxl, hyl, commonPrefix]
      obtain ⟨hi, b, hb⟩ := ihl hl hxl hyl
      rw [hv]
      exact ⟨hi, b, hb⟩
    · have hyr : y ∈ r.leaves := hy.resolve_left hyl
      have hv : (node l r).lca x y = [] := by
        simp [lca, addrOf, hxl, hyl, commonPrefix]
      rw [hv]
      refine ⟨⟨l, r, rfl⟩, false, ?_, ?_⟩ <;> simp [leafSetAt, subtreeAt, hxl, hyr]
    · have hxr : x ∈ r.leaves := hx.resolve_left hxl
      have hv : (node l r).lca x y = [] := by
        simp [lca, addrOf, hxl, hyl, commonPrefix]
      rw [hv]
      refine ⟨⟨l, r, rfl⟩, true, ?_, ?_⟩ <;> simp [leafSetAt, subtreeAt, hyl, hxr]
    · have hxr : x ∈ r.leaves := hx.resolve_left hxl
      have hyr : y ∈ r.leaves := hy.resolve_left hyl
      have hv : (node l r).lca x y = true :: r.lca x y := by
        simp [lca, addrOf, hxl, hyl, commonPrefix]
      obtain ⟨hi, b, hb⟩ := ihr hr hxr hyr
      rw [hv]
      exact ⟨hi, b, hb⟩

/-- The lowest common ancestor is the internal vertex with `x` below one child and `y` below the
other. -/
theorem lca_eq_of_mem {t : GeneTree X} (ht : t.leaves.Nodup) {x y : X} {v : List Bool} {b : Bool}
    (hx : x ∈ t.leafSetAt (v ++ [b])) (hy : y ∈ t.leafSetAt (v ++ [!b])) : t.lca x y = v := by
  obtain ⟨-, s, hs⟩ := (mem_leafSetAt_iff ht).1 hx
  obtain ⟨-, s', hs'⟩ := (mem_leafSetAt_iff ht).1 hy
  simp only [List.append_assoc, List.singleton_append] at hs hs'
  rw [lca, ← hs, ← hs']
  exact fdn_commonPrefix_append_cons v b s s'

/-! ### Sums along paths -/

/-- **Eq. 7**, for any function `g` of the leaf sets: `p[root] = 0`. -/
theorem pathSum_nil {R : Type*} [AddCommMonoid R] (t : GeneTree X) (g : Finset X → R) :
    t.pathSum g [] = 0 := by
  simp [pathSum]

omit [DecidableEq X] in
/-- The sibling of a vertex of a path at depth `i` does not depend on the path below it. -/
theorem fdn_offChild_append_of_lt {v : List Bool} (w : List Bool) {i : ℕ} (hi : i < v.length) :
    offChild (v ++ w) i = offChild v i := by
  simp only [offChild, List.take_append_of_le_length hi.le, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi]

/-- **Eq. 7**, for any function `g` of the leaf sets: `p[v] = p[v.parent] + g[v.sibling]`. -/
theorem pathSum_append_singleton {R : Type*} [AddCommMonoid R] (t : GeneTree X)
    (g : Finset X → R) (v : List Bool) (b : Bool) :
    t.pathSum g (v ++ [b]) = t.pathSum g v + g (t.leafSetAt (v ++ [!b])) := by
  simp only [pathSum, List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [fdn_offChild_append_of_lt [b] (Finset.mem_range.1 hi)]
  · simp [offChild]

/-- The difference of the prefixes of a vertex `u` and of a vertex `a` on the path to it is the sum
of `g` over the subtrees adjacent to the path from `a` down to `u`, `P(a, u)`. -/
theorem pathSum_sub_pathSum {R : Type*} [AddCommGroup R] (t : GeneTree X) (g : Finset X → R)
    {a u : List Bool} (hau : a <+: u) :
    t.pathSum g u - t.pathSum g a = ∑ w ∈ offPath a u, g (t.leafSetAt w) := by
  obtain ⟨s, rfl⟩ := hau
  have hlow : (range (a ++ s).length).filter (fun i => ¬ a.length ≤ i) = range a.length := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.length_append, not_le]
    omega
  have hsame : ∑ i ∈ (range (a ++ s).length).filter (fun i => ¬ a.length ≤ i),
      g (t.leafSetAt (offChild (a ++ s) i)) =
        ∑ i ∈ range a.length, g (t.leafSetAt (offChild a i)) := by
    rw [hlow]
    exact Finset.sum_congr rfl fun i hi => by
      rw [fdn_offChild_append_of_lt s (Finset.mem_range.1 hi)]
  rw [pathSum, pathSum, ← Finset.sum_filter_add_sum_filter_not (range (a ++ s).length)
    (fun i => a.length ≤ i), hsame, add_sub_cancel_right, offPath, Finset.sum_image]
  intro i hi j hj hij
  have := congrArg List.length hij
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_append] at hi hj
  simp only [offChild, List.length_append, List.length_take, List.length_singleton] at this
  omega

end Phylogenetics.GeneTree
