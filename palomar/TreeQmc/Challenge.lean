module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic

/-! # TREE-QMC (Han, Molloy 2023): the statements of record

Y. Han, E. K. Molloy, *Improving quartet graph construction for scalable and accurate species tree
estimation from gene trees*, Genome Research 33 (2023) 1042-1052,
<https://doi.org/10.1101/gr.277629.122>, with its Supplemental Materials.

TREE-QMC builds a species tree by divide and conquer. At each step it forms the quartet graph of
wQMC on the labels of the current subproblem (species, called singletons, and artificial taxa that
stand for the species on the other side of an earlier bipartition) and seeks a max cut. The paper
computes the graph directly from the gene trees, with quartet weights normalized by importance
values of the species.

**Conventions.** A gene tree is a rooted binary tree (`Model.GeneTree`) whose leaves are species,
each once (`t.leaves.Nodup`); an unrooted gene tree is represented by any of its rootings, which
displays the same quartets. A vertex is the list of turns from the root (`false` left, `true`
right); `t.leafSetAt v` is the set of species below `v`, `t.leafSetAbove v` the others,
`t.addrOf x` the vertex of the leaf `x`, `t.lca x y` the lowest common ancestor of `x` and `y`.
`t.Displays a b c e` says that the gene tree displays the quartet `ab|ce` (on four distinct taxa: the
definition alone does not make them distinct, and the statements use it on distinct ones). A `Labelling` gives each
species its label in the subproblem, says which labels are artificial taxa, and gives each species
its importance value; it is valid when a singleton labels one species, of importance 1.

**The statements.**

* `lemma1` (**Lemma 1**): the total weight `I(z) I(w)` of the unordered pairs of species of a set
  `s` with distinct labels is the modified binomial coefficient
  `g₀ = C(c₀, 2) + c₀ G₁ + (G₁² - G₂) / 2` (Eq. 11).
* `badEdge_quartetWeight`, `goodEdge_quartetWeight`: summed over the gene trees, the weights
  `B[X, Y]` and `G[X, Y]` that TREE-QMC computes from the gene trees (Eq. 13) are the bad and good
  edges of wQMC's quartet graph for the quartet weights of Eq. 3, `f(M, N | O, P) =
  ∑ I(m) I(n) I(o) I(p)` over the displayed quartets `m, n | o, p` with these labels: each quartet
  tree `A, B | C, D` adds its weight to the bad edges `(A, B)`, `(C, D)` and to the four good edges.
* `equation6` (**Eqs. 6-10**): for a singly labeled gene tree (every species its own label, of
  importance 1), `B[X, Y]`, the number of displayed quartets `x, y | z, w`, is
  `C(n - c[lca(x, y)], 2) + (p[x] - p[lca(x, y).left]) + (p[y] - p[lca(x, y).right])`, where
  `c[v]` is the number of leaves below `v` and the prefix `p[v]` is `∑ C(c[u], 2)` over the
  siblings `u` of the vertices on the path from the root to `v`.
* `theorem4`, `theorem5` (**Theorems 4 and 5**): Algorithm 2 computes `B[X, Y]`, and Algorithm 3
  computes `G[X, Y]` from it, for any valid labelling and distinct taxa `X, Y` (for Algorithm 3,
  singletons labelling leaves of the gene tree). The algorithms are those of the Supplemental
  Materials, Section 5.4, with the misprints of Algorithms 1-3 read as Sections 5.2-5.3, Eq. 14
  and the proofs of Lemmas 4-6 describe them.
* `one_vote`: with every species a leaf of each gene tree and the importance values of each label
  summing to 1 (the normalization), the three quartet trees on four labels have weights summing to
  the number `k` of gene trees: "each gene tree gets one vote for each subset of four labels,
  although this vote can be split across the three possible quartets".
* `sum_importance` (**Eq. 5**): the nonuniform importance values `I(z) = ∏ 1 / outdegree(v)` over
  the path from the root of `T_Z` to `z` sum to 1; `eq5_example`: on `T_Z = (6, 7, (0, 9)X)Z`,
  `I(6) = I(7) = 1/3` and `I(0) = I(9) = 1/6`.
* `theorem1` (**Theorem 1**): computing `B` and `G` for one gene tree with `n` leaves costs
  `O(s² n)` operations, `s` the number of labels of the subproblem. The costs are the operations
  that the proofs count: the table entries of the preprocessing, the iterations of Algorithm 2
  (each triple `(v, X, Y)` that its loops enumerate) and the entries of Algorithm 3.
* `theorem2` (**Theorem 2**): seeking the cut costs `O(s²)`, again as the operations that the proofs
  of Lemma 3 and Theorem 2 count: six steps of the binary search for `α` on `[0, 6]` to precision
  `0.1`, each forming `G - α B` and running Algorithm 4 (`N = 10` restarts, `M = 200` steps of
  gradient descent, sorting by merge sort).
* `theorem3` (**Theorem 3**): on `n = 2^p + 2` species and `k ≥ 1` gene trees, a perfectly
  balanced division (at depth `i`, `2^i` subproblems of `2^(p-i) + 2` labels) costs `O(n³ k)`.
* `fig6_bad` (Fig. 6): on the tree of the figure, `B[0, 17] = 16`, a value that the figure computes
  as `C(3,2) + C(3,2) + C(2,2) + C(4,2) + C(3,2) + C(1,2)`.

-/

-- BEGIN SHARED DEFINITIONS

@[expose] public noncomputable section

namespace TreeQmc

open Finset

/-! ## The labels of a subproblem -/

/-- The labels of the species in a subproblem of TREE-QMC's divide phase (Han, Molloy 2023,
Methods; Supplemental Materials, Section 1 and Fig. S1). -/
structure Labelling (S L : Type*) where
  /-- The label of each species in the subproblem: the species itself (a singleton), or the
  artificial taxon that stands for it. -/
  label : S → L
  /-- Whether a label is an artificial taxon; the other labels are singletons. -/
  isArt : L → Bool
  /-- The importance value `I(m)` of each species `m`. -/
  imp : S → ℝ

namespace Labelling

variable {S L : Type*}

/-- What TREE-QMC's algorithm assumes of the labels: a singleton labels one species, and its
importance value is 1 ("the importance values of singletons are set to 1", Methods, Eq. 13). -/
structure IsValid (ℓ : Labelling S L) : Prop where
  eq_of_label_eq : ∀ m n, ℓ.isArt (ℓ.label m) = false → ℓ.label m = ℓ.label n → m = n
  imp_eq_one : ∀ m, ℓ.isArt (ℓ.label m) = false → ℓ.imp m = 1

/-- The labelling of a singly labelled gene tree, with every importance value 1: every species is
a singleton (Methods, "Idea behind efficient quartet graph construction"). -/
def trivial (S : Type*) : Labelling S S := ⟨id, fun _ => false, fun _ => 1⟩

end Labelling

section Counts

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)

/-- `c₀[v]` for the species `s` below (or above) a vertex: the number of them labelled by
singletons. -/
def c0 (s : Finset S) : ℕ := (s.filter fun m => ℓ.isArt (ℓ.label m) = false).card

/-- `c_D[v]` for the species `s` below (or above) a vertex: the sum of the importance values of the
species of `s` labelled `D` (Methods: "we set `c_D[v]` to be the sum of the importance values of
the leaves below `v` that are labeled by `D`"). For a singleton `D` of a valid labelling this is `1`
or `0`; with every importance value 1 it is the number of species of `s` labelled `D`. -/
def cnt (D : L) (s : Finset S) : ℝ := ∑ m ∈ s with ℓ.label m = D, ℓ.imp m

/-- `A(v)`: the artificial taxa that label a species of `s`. -/
def artIn (s : Finset S) : Finset L := (s.filter fun m => ℓ.isArt (ℓ.label m)).image ℓ.label

/-- `G₁[v] = ∑_{D ∈ A(v)} c_D[v]`. -/
def G1 (s : Finset S) : ℝ := ∑ D ∈ artIn ℓ s, cnt ℓ D s

/-- `G₂[v] = ∑_{D ∈ A(v)} c_D[v]²`. -/
def G2 (s : Finset S) : ℝ := ∑ D ∈ artIn ℓ s, cnt ℓ D s ^ 2

/-- **Eq. 11** (`eq:11`), the modified binomial coefficient
`g₀[v] = C(c₀[v], 2) + c₀[v] G₁[v] + (G₁[v]² - G₂[v]) / 2`. -/
def g0 (s : Finset S) : ℝ :=
  ((c0 ℓ s).choose 2 : ℝ) + c0 ℓ s * G1 ℓ s + (G1 ℓ s ^ 2 - G2 ℓ s) / 2

/-- **Supplement, Eq. 4**, the modified binomial coefficient excluding the artificial taxon `Y`:
`g_Y[u] = C(c₀[u], 2) + c₀[u] (G₁[u] - c_Y[u]) + ((G₁[u] - c_Y[u])² - (G₂[u] - c_Y[u]²)) / 2`. -/
def gY (Y : L) (s : Finset S) : ℝ :=
  ((c0 ℓ s).choose 2 : ℝ) + c0 ℓ s * (G1 ℓ s - cnt ℓ Y s) +
    ((G1 ℓ s - cnt ℓ Y s) ^ 2 - (G2 ℓ s - cnt ℓ Y s ^ 2)) / 2

/-- **Supplement, Section 5.3**, the modified binomial coefficient excluding the artificial taxa
`X` and `Y`: `g_{X,Y}[v] = C(c₀[v], 2) + c₀[v] (G₁[v] - c_Y[v] - c_X[v]) +
((G₁[v] - c_Y[v] - c_X[v])² - (G₂[v] - c_Y[v]² - c_X[v]²)) / 2`. -/
def gXY (X Y : L) (s : Finset S) : ℝ :=
  ((c0 ℓ s).choose 2 : ℝ) + c0 ℓ s * (G1 ℓ s - cnt ℓ Y s - cnt ℓ X s) +
    ((G1 ℓ s - cnt ℓ Y s - cnt ℓ X s) ^ 2 - (G2 ℓ s - cnt ℓ Y s ^ 2 - cnt ℓ X s ^ 2)) / 2

/-- The total weight `I(z) I(w)` of the pairs `{z, w}` of species of `s` with distinct labels, both
outside `E`: `∑_{z, w ∈ L(u) : Z ≠ W} I(z) I(w)` for `E = ∅` (Lemma 1), with `Z, W ≠ Y` for
`E = {Y}` and `Z, W ≠ X, Y` for `E = {X, Y}` (the proof of Lemma 4). The pairs are unordered: the
double sum counts each twice. -/
def pairWeight (E : Finset L) (s : Finset S) : ℝ :=
  (∑ z ∈ s, ∑ w ∈ s,
    if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ E ∧ ℓ.label w ∉ E then ℓ.imp z * ℓ.imp w else 0) / 2

/-- `b`: the number of artificial taxa among the labels `Λ` of the subproblem. -/
def numArtificial (Λ : Finset L) : ℕ := (Λ.filter fun D => ℓ.isArt D = true).card

end Counts

/-- The entries of `G` that Algorithm 3 computes: one per pair of taxa of the subproblem with the
labels `Λ`. -/
def alg3Iterations {L : Type*} (Λ : Finset L) : ℕ := Λ.card ^ 2

/-! ## Importance values from the divide phase (Eq. 5) -/

/-- A rooted tree whose leaves are labelled by species and whose internal vertices have any number
of children, in order: the tree `T_Z` of an artificial taxon `Z`. -/
inductive RTree (S : Type*) where
  | leaf (z : S)
  | node (children : List (RTree S))

namespace RTree

variable {S : Type*} [DecidableEq S]

/-- The species at the leaves, from left to right. -/
def leaves : RTree S → List S
  | leaf z => [z]
  | node cs => (cs.map leaves).flatten

/-- Every internal vertex has at least one child. -/
def WellFormed : RTree S → Prop
  | leaf _ => True
  | node cs => cs ≠ [] ∧ ∀ c ∈ cs, WellFormed c

/-- The out-degrees of the vertices of `path(T, z)`: the internal vertices whose subtree has a leaf
labelled `z`, from the root down. -/
def outdegrees : RTree S → S → List ℕ
  | leaf _, _ => []
  | node cs, z =>
      if z ∈ (node cs).leaves then cs.length :: (cs.map fun c => outdegrees c z).flatten else []

/-- **Eq. 5** (`eq:5`): `I(z) = ∏_{v ∈ path(T_Z, z)} 1 / outdegree(v)`. -/
def importance (T : RTree S) (z : S) : ℝ :=
  ((T.outdegrees z).map fun d : ℕ => ((d : ℝ))⁻¹).prod

end RTree

/-- The tree `T_Z = (6, 7, (0, 9)X)Z` of the example of Fig. 1 and Eq. 5, on the species `0, …, 10`. -/
def exampleTZ : RTree (Fin 11) :=
  .node [.leaf 6, .leaf 7, .node [.leaf 0, .leaf 9]]

/-! ## Seeking a cut: the cost of the search for `α` -/

/-- The comparisons of merge sort on `s` numbers, at most `s ⌈log₂ s⌉`: "sorting the elements of `θ`,
which if can done with a reasonable method takes `O(s log s)` time". -/
def mergeSortBound (s : ℕ) : ℕ := s * Nat.clog 2 s

/-- The operations of Algorithm 4 with `N` restarts and `M` iterations of gradient descent on a graph
with `s` vertices, sorting with `sort s` comparisons: line 1 (`s`); then `N` times: line 4 (`s`),
line 5 (`M` steps, each evaluating `f` and `∇f`, `s²` terms each), line 6 (`sort s`), line 7 (`s` to
read the cut off the angles and `s²` for its weight), lines 9-19 (at most `s + 1` cuts, each by
moving one vertex, at `s` each). -/
def alg4Cost (sort : ℕ → ℕ) (N M s : ℕ) : ℕ :=
  s + N * (s + M * (2 * s ^ 2) + sort s + (s + s ^ 2) + (s + 1) * s)

/-- The steps of a binary search over an interval of length `len` to precision `ε`: the number of
halvings, `⌈log₂ (len / ε)⌉`. -/
def bisectionSteps (len ε : ℝ) : ℕ := ⌈Real.logb 2 (len / ε)⌉₊

/-- The cost of TREE-QMC's approach for cutting the quartet graph on `s` vertices: each step of the
binary search for `α` on `[0, 6]` to precision `0.1` forms the weights `G - α B` (`s²` entries) and
runs Algorithm 4 with `N = 10` and `M = 200`. -/
def cutCost (s : ℕ) : ℕ := bisectionSteps 6 (1 / 10) * (s ^ 2 + alg4Cost mergeSortBound 10 200 s)

/-! ## Gene trees -/

namespace Model

/-- A rooted binary gene tree whose leaves are labelled by taxa of `X` (a copy of
`Phylogenetics.GeneTree`). -/
inductive GeneTree (X : Type*) where
  | leaf (x : X)
  | node (l r : GeneTree X)

namespace GeneTree

variable {X : Type*}

/-- The labels of the leaves, from left to right. -/
def leaves : GeneTree X → List X
  | leaf x => [x]
  | node l r => l.leaves ++ r.leaves

/-- The subtree below the vertex reached from the root by the turns `v` (`false` to the left child,
`true` to the right child); `none` when `v` leads out of the tree. -/
def subtreeAt : GeneTree X → List Bool → Option (GeneTree X)
  | t, [] => some t
  | leaf _, _ :: _ => none
  | node l _, false :: v => subtreeAt l v
  | node _ r, true :: v => subtreeAt r v

/-- The internal vertices `V(T)`, by their paths from the root. -/
def internalVertices : GeneTree X → Finset (List Bool)
  | leaf _ => ∅
  | node l r => insert [] (l.internalVertices.map ⟨(false :: ·), List.cons_injective⟩ ∪
      r.internalVertices.map ⟨(true :: ·), List.cons_injective⟩)

/-- The child of the vertex `v.take i` that is not on the path to `v`. -/
def offChild (v : List Bool) (i : ℕ) : List Bool := v.take i ++ [!v.getD i false]

/-- The longest common prefix of two lists of turns. -/
def commonPrefix : List Bool → List Bool → List Bool
  | b :: u, c :: w => if b = c then b :: commonPrefix u w else []
  | _, _ => []

variable [DecidableEq X]

/-- The set of the taxa at the leaves. -/
def leafSet (t : GeneTree X) : Finset X := t.leaves.toFinset

/-- The clusters: for each node, the set of the taxa at the leaves below it. -/
def clusters : GeneTree X → Finset (Finset X)
  | leaf x => {{x}}
  | node l r => insert (l.leafSet ∪ r.leafSet) (l.clusters ∪ r.clusters)

/-- The restriction to the taxa of `S`, the nodes left with one child suppressed; `none` if no leaf
is labelled in `S`. -/
def restrict (S : Finset X) : GeneTree X → Option (GeneTree X)
  | leaf x => if x ∈ S then some (leaf x) else none
  | node l r =>
      match l.restrict S, r.restrict S with
      | some l', some r' => some (node l' r')
      | some l', none => some l'
      | none, r' => r'

/-- The gene tree displays the quartet `ab|ce`: its restriction to `{a, b, c, e}` has these taxa at
its leaves, and `{a, b}` or `{c, e}` is a cluster of it. The four taxa are not required to be
distinct (a gene tree displays `a, a | c, e` whenever `{a}` is a cluster); the definitions below
use it on four distinct taxa. -/
def Displays (t : GeneTree X) (a b c e : X) : Prop :=
  ∃ q, t.restrict {a, b, c, e} = some q ∧ q.leafSet = {a, b, c, e} ∧
    ({a, b} ∈ q.clusters ∨ {c, e} ∈ q.clusters)

instance (t : GeneTree X) (a b c e : X) : Decidable (t.Displays a b c e) :=
  match h : t.restrict {a, b, c, e} with
  | some q => decidable_of_iff (q.leafSet = {a, b, c, e} ∧
      ({a, b} ∈ q.clusters ∨ {c, e} ∈ q.clusters)) (by simp [Displays, h])
  | none => isFalse (by simp [Displays, h])

/-- `L(v)`: the taxa at the leaves below the vertex `v`; empty if `v` is not a vertex. -/
def leafSetAt (t : GeneTree X) (v : List Bool) : Finset X :=
  ((t.subtreeAt v).map leafSet).getD ∅

/-- The taxa at the leaves not below `v`, those "above" `v`. -/
def leafSetAbove (t : GeneTree X) (v : List Bool) : Finset X := t.leafSet \ t.leafSetAt v

/-- The vertex of the leaf labelled `x`: the path from the root to the leftmost leaf labelled `x`. -/
def addrOf : GeneTree X → X → List Bool
  | leaf _, _ => []
  | node l r, x => if x ∈ l.leaves then false :: l.addrOf x else true :: r.addrOf x

/-- `lca(x, y)`: the longest common prefix of the paths from the root to `x` and to `y`. -/
def lca (t : GeneTree X) (x y : X) : List Bool := commonPrefix (t.addrOf x) (t.addrOf y)

/-- The prefix `p[v]` for `g`: the sum of `g` over the subtrees off the path from the root to `v`. -/
def pathSum (t : GeneTree X) (g : Finset X → ℝ) (v : List Bool) : ℝ :=
  ∑ i ∈ range v.length, g (t.leafSetAt (offChild v i))

end GeneTree

/-! ### Quartet trees and the quartet graph -/

/-- A resolved quartet tree `ab|cd` on `X`: the unordered pair of its cherries. -/
def IsQuartetTree {X : Type*} [DecidableEq X] (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The resolved quartet trees on `X`. -/
abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance {X : Type*} [Fintype X] [DecidableEq X] : Fintype (QuartetTree X) := Fintype.ofFinite _

/-- The four taxa of a quartet tree. -/
def QuartetTree.taxa {X : Type*} [DecidableEq X] (s : QuartetTree X) : Finset X := s.val.sup id

/-- Taxa `a`, `e` are in different cherries of the quartet tree `s`. -/
def Separated {X : Type*} [DecidableEq X] (s : QuartetTree X) (a e : X) : Prop :=
  a ∈ s.taxa ∧ e ∈ s.taxa ∧ ∀ B ∈ s.val, ¬ (a ∈ B ∧ e ∈ B)

open scoped Classical in
/-- The bad edge `(X, Y)` of wQMC's quartet graph for the weighted quartet trees `w`: the total
weight of the quartet trees in which `X, Y` form a cherry. -/
def badEdge {L : Type*} [Fintype L] [DecidableEq L] (w : QuartetTree L → ℝ) (X Y : L) : ℝ :=
  ∑ q, if ({X, Y} : Finset L) ∈ q.val then w q else 0

open scoped Classical in
/-- The good edge `(X, Y)`: the total weight of the quartet trees in which `X` and `Y` are in
different cherries. -/
def goodEdge {L : Type*} [Fintype L] [DecidableEq L] (w : QuartetTree L → ℝ) (X Y : L) : ℝ :=
  ∑ q, if Separated q X Y then w q else 0

section Paper

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)

/-- The weight of the quartet tree `q` on labels from the gene trees `ts`: Eq. 3 summed over the
gene trees, for any way of writing `q` as `M, N | O, P`; each displayed quartet on leaves is counted
in its eight orders, hence the division by 8. -/
def quartetWeight {k : ℕ} (ts : Fin k → GeneTree S) (q : QuartetTree L) : ℝ :=
  (∑ i, ∑ m ∈ (ts i).leafSet, ∑ n ∈ (ts i).leafSet, ∑ o ∈ (ts i).leafSet, ∑ p ∈ (ts i).leafSet,
    if ({{ℓ.label m, ℓ.label n}, {ℓ.label o, ℓ.label p}} : Finset (Finset L)) = q.val ∧
        (ts i).Displays m n o p
      then ℓ.imp m * ℓ.imp n * ℓ.imp o * ℓ.imp p else 0) / 8

/-- `B[X, Y]` for the gene tree `t` (`eq:13`, Eq. 13): the total weight `I(m) I(n) I(z) I(w)` of the quartets
`m, n | z, w` displayed by `t` with `m` labelled `X`, `n` labelled `Y`, and `z, w` labelled by two
distinct labels other than `X, Y`. The pairs `{z, w}` are unordered: the double sum counts each
twice. -/
def bad (t : GeneTree S) (X Y : L) : ℝ :=
  (∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
    if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
        ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧ t.Displays m n z w
      then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0) / 2

/-- `G[X, Y]` for the gene tree `t`: the same total weight over the quartets on `m, n, z, w` in
which `X, Y` are not siblings, `m, z | n, w` or `m, w | n, z`. -/
def good (t : GeneTree S) (X Y : L) : ℝ :=
  (∑ m ∈ t.leafSet, ∑ n ∈ t.leafSet, ∑ z ∈ t.leafSet, ∑ w ∈ t.leafSet,
    if ℓ.label m = X ∧ ℓ.label n = Y ∧ ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ≠ X ∧
        ℓ.label z ≠ Y ∧ ℓ.label w ≠ X ∧ ℓ.label w ≠ Y ∧
        (t.Displays m z n w ∨ t.Displays m w n z)
      then ℓ.imp m * ℓ.imp n * ℓ.imp z * ℓ.imp w else 0) / 2

/-- `c[v]`: the number of taxa below the vertex `v`. -/
def leafCount (t : GeneTree S) (v : List Bool) : ℕ := (t.leafSetAt v).card

/-- `p[v]` (Eq. 7): the number of ways to select two taxa from the same subtree, over the subtrees
off the path from the root to `v`. -/
def prefixCount (t : GeneTree S) (v : List Bool) : ℝ :=
  t.pathSum (fun s => ((s.card.choose 2 : ℕ) : ℝ)) v

/-- Algorithm 1, lines 1-10: the preorder traversal that sets `p[root] = acc` and
`p[v] ← p[v.parent] + g[v.sibling]` at every other vertex, read at the vertex `v`. -/
def prefixTable (g : Finset S → ℝ) : GeneTree S → ℝ → List Bool → ℝ
  | _, acc, [] => acc
  | .leaf _, _, _ :: _ => 0
  | .node l r, acc, false :: v => prefixTable g l (acc + g r.leafSet) v
  | .node l r, acc, true :: v => prefixTable g r (acc + g l.leafSet) v

/-- Algorithm 1, lines 11-23: the postorder traversal `f[leaf] ← 0`,
`f[v] ← f[v.left] + f[v.right] + c[v.left] g[v.right] + c[v.right] g[v.left]`. -/
def tripletRec (c g : Finset S → ℝ) : GeneTree S → ℝ
  | .leaf _ => 0
  | .node l r => tripletRec c g l + tripletRec c g r + c l.leafSet * g r.leafSet +
      c r.leafSet * g l.leafSet

/-- The table of `tripletRec`, read at the vertex `v` (`0` off the tree). -/
def tripletTable (c g : Finset S → ℝ) (t : GeneTree S) (v : List Bool) : ℝ :=
  ((t.subtreeAt v).map (tripletRec c g)).getD 0

/-- The labels of the leaves below the vertex `v`. -/
def labelsAt (t : GeneTree S) (v : List Bool) : Finset L := (t.leafSetAt v).image ℓ.label

/-- Algorithm 2, lines 4-21: `A_v[X, Y] + L_v[X, Y] + R_v[X, Y]`, for `X` below `v.left` and `Y`
below `v.right`, from the tables of Algorithm 1 and the counts at `v`, by the formulas of Lemma 4. -/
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

/-- Algorithm 2: for each internal vertex `v`, each taxon `X'` below `v.left` and each `Y' ≠ X'`
below `v.right`, the step is added to `B[X', Y']` and to `B[Y', X']`; the entry `B[X, Y]`. -/
def algorithm2 (t : GeneTree S) (X Y : L) : ℝ :=
  ∑ v ∈ t.internalVertices, ∑ X' ∈ labelsAt ℓ t (v ++ [false]), ∑ Y' ∈ labelsAt ℓ t (v ++ [true]),
    if X' ≠ Y' then
      (if X' = X ∧ Y' = Y then alg2Step ℓ t v X' Y' else 0) +
        (if Y' = X ∧ X' = Y then alg2Step ℓ t v X' Y' else 0)
    else 0

/-- Algorithm 3: `G[X, Y]` from `B[X, Y]` and the values at the root `r` of the gene tree. -/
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

/-- The preprocessing phase of Theorem 1's proof, counted in table entries over the vertices of
`t`: `c₀`, `g₀`, `p₀` (one each); `c_Y`, `g_Y`, `p_X`, `f_{Y,0}` (`b` each); `G₁`, `G₂` (`b` reads
each); `g_{X,Y}`, `f_{Y,X}` (`b²` each). -/
def preprocessingCost (Λ : Finset L) (t : GeneTree S) : ℕ :=
  (t.internalVertices.card + t.leaves.length) *
    (3 + 6 * numArtificial ℓ Λ + 2 * numArtificial ℓ Λ ^ 2)

/-- The iterations of Algorithm 2 (lines 4-23), each of constant cost: the triples `(v, X, Y)` with
`v` internal, `X` below `v.left`, `Y ≠ X` below `v.right`. -/
def alg2Iterations (t : GeneTree S) : ℕ :=
  ∑ v ∈ t.internalVertices,
    ((labelsAt ℓ t (v ++ [false]) ×ˢ labelsAt ℓ t (v ++ [true])).filter fun p => p.1 ≠ p.2).card

/-- The cost of computing `B` and `G` for one gene tree with Algorithms 1-3. -/
def graphCost (Λ : Finset L) (t : GeneTree S) : ℕ :=
  preprocessingCost ℓ Λ t + alg2Iterations ℓ t + alg3Iterations Λ

end Paper

/-- The tree of Fig. 6, on the species `0, …, 17`, rooted as in its panels B and C: on the path from
`0` to `17` hang, in order, `((1, 2), 3)`, `((4, 5), 6)`, `(7, 8)`, `((9, 10), (11, 12))`,
`(13, (14, 15))` and `16`; the root is on the edge above the cherry `(11, 12)`. -/
def fig6Tree : GeneTree (Fin 18) :=
  .node
    (.node (.node (.leaf 9) (.leaf 10))
      (.node
        (.node
          (.node (.node (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3)) (.leaf 0))
            (.node (.node (.leaf 4) (.leaf 5)) (.leaf 6)))
          (.node (.leaf 7) (.leaf 8)))
        (.node (.node (.leaf 13) (.node (.leaf 14) (.leaf 15))) (.node (.leaf 16) (.leaf 17)))))
    (.node (.leaf 11) (.leaf 12))

end Model

end TreeQmc

end

-- END SHARED DEFINITIONS

public section

namespace TreeQmcChallenge

open Finset TreeQmc

/-- **Lemma 1.** The total weight of the pairs of species of `s` with distinct labels is `g₀`. -/
theorem lemma1 {S L : Type*} [DecidableEq S] [DecidableEq L] {ℓ : Labelling S L}
    (hℓ : ℓ.IsValid) (s : Finset S) : pairWeight ℓ ∅ s = g0 ℓ s := by
  sorry

/-- **The quartet graph from the gene trees**, bad edges. -/
theorem badEdge_quartetWeight {S L : Type*} [DecidableEq S] [DecidableEq L] [Fintype L]
    (ℓ : Labelling S L) {k : ℕ} (ts : Fin k → Model.GeneTree S) (hts : ∀ i, (ts i).leaves.Nodup)
    {X Y : L} (hXY : X ≠ Y) :
    Model.badEdge (Model.quartetWeight ℓ ts) X Y = ∑ i, Model.bad ℓ (ts i) X Y := by
  sorry

/-- **The quartet graph from the gene trees**, good edges. -/
theorem goodEdge_quartetWeight {S L : Type*} [DecidableEq S] [DecidableEq L] [Fintype L]
    (ℓ : Labelling S L) {k : ℕ} (ts : Fin k → Model.GeneTree S) (hts : ∀ i, (ts i).leaves.Nodup)
    {X Y : L} (hXY : X ≠ Y) :
    Model.goodEdge (Model.quartetWeight ℓ ts) X Y = ∑ i, Model.good ℓ (ts i) X Y := by
  sorry

/-- **Normalization**: each gene tree casts one vote, split over the three quartet trees, on each set
of four labels. -/
theorem one_vote {S L : Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    (ℓ : Labelling S L) {k : ℕ} (ts : Fin k → Model.GeneTree S)
    (hts : ∀ i, (ts i).leaves.Nodup ∧ (ts i).leafSet = univ) {q : Finset L} (hq : q.card = 4)
    (hnorm : ∀ D ∈ q, ∑ m with ℓ.label m = D, ℓ.imp m = 1) :
    ∑ r ∈ univ.filter (fun r : Model.QuartetTree L => r.taxa = q), Model.quartetWeight ℓ ts r = k := by
  sorry

/-- **Eqs. 6-10.** For a singly labeled gene tree rooted anywhere, with `x` below the left child of
`lca(x, y)`: `B[X, Y] = C(n - c[lca(x, y)], 2) + (p[x] - p[lca(x, y).left]) +
(p[y] - p[lca(x, y).right])`. -/
theorem equation6 {S : Type*} [DecidableEq S] {t : Model.GeneTree S} (ht : t.leaves.Nodup) {x y : S}
    (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) (hxy : x ≠ y)
    (hleft : x ∈ t.leafSetAt (t.lca x y ++ [false])) :
    Model.bad (Labelling.trivial S) t x y =
      ((t.leafSet.card - Model.leafCount t (t.lca x y)).choose 2 : ℝ) +
        (Model.prefixCount t (t.addrOf x) - Model.prefixCount t (t.lca x y ++ [false])) +
        (Model.prefixCount t (t.addrOf y) - Model.prefixCount t (t.lca x y ++ [true])) := by
  sorry

/-- **Theorem 4.** Algorithm 2 computes `B[X, Y]`. -/
theorem theorem4 {S L : Type*} [DecidableEq S] [DecidableEq L] {ℓ : Labelling S L}
    (hℓ : ℓ.IsValid) {t : Model.GeneTree S} (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y) :
    Model.algorithm2 ℓ t X Y = Model.bad ℓ t X Y := by
  sorry

/-- **Theorem 5.** Algorithm 3 computes `G[X, Y]` from the `B` of Algorithm 2. -/
theorem theorem5 {S L : Type*} [DecidableEq S] [DecidableEq L] {ℓ : Labelling S L}
    (hℓ : ℓ.IsValid) {t : Model.GeneTree S} (ht : t.leaves.Nodup) {X Y : L} (hXY : X ≠ Y)
    (hXs : ℓ.isArt X = false → ∃ x ∈ t.leafSet, ℓ.label x = X)
    (hYs : ℓ.isArt Y = false → ∃ y ∈ t.leafSet, ℓ.label y = Y) :
    Model.algorithm3 ℓ t (Model.algorithm2 ℓ t) X Y = Model.good ℓ t X Y := by
  sorry

/-- **Eq. 5.** The importance values of the leaves of `T_Z` sum to 1. -/
theorem sum_importance {S : Type*} [DecidableEq S] {T : RTree S} (hT : T.WellFormed)
    (hnd : T.leaves.Nodup) : (T.leaves.map T.importance).sum = 1 := by
  sorry

/-- **Eq. 5**, the example: `I(6) = I(7) = 1/3`, `I(0) = I(9) = 1/6` on `(6, 7, (0, 9)X)Z`. -/
theorem eq5_example :
    exampleTZ.importance 6 = 1 / 3 ∧ exampleTZ.importance 7 = 1 / 3 ∧
      exampleTZ.importance 0 = 1 / 6 ∧ exampleTZ.importance 9 = 1 / 6 := by
  sorry

/-- **Theorem 1.** `B` and `G` cost `O(s² n)` per gene tree. -/
theorem theorem1 : ∃ C : ℕ, ∀ {S L : Type} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)
    (Λ : Finset L) (t : Model.GeneTree S), ℓ.IsValid → t.leaves.Nodup →
    (∀ m ∈ t.leaves, ℓ.label m ∈ Λ) → Model.graphCost ℓ Λ t ≤ C * Λ.card ^ 2 * t.leaves.length := by
  sorry

/-- **Theorem 2.** Seeking the cut costs `O(s²)`. -/
theorem theorem2 : ∃ C : ℕ, ∀ s, 1 ≤ s → cutCost s ≤ C * s ^ 2 := by
  sorry

/-- **Theorem 3.** A perfectly balanced run costs `O(n³ k)`. -/
theorem theorem3 : ∃ C : ℕ, ∀ (p k : ℕ) {S L : Type} [Fintype S] [DecidableEq S] [DecidableEq L]
    (ts : Fin k → Model.GeneTree S) (ℓ : ℕ → ℕ → Labelling S L) (Λ : ℕ → ℕ → Finset L),
    Fintype.card S = 2 ^ p + 2 → 1 ≤ k →
    (∀ q, (ts q).leaves.Nodup ∧ (ts q).leafSet = univ) →
    (∀ i ≤ p, ∀ j < 2 ^ i, (ℓ i j).IsValid ∧ (Λ i j).card = 2 ^ (p - i) + 2 ∧
      ∀ m, (ℓ i j).label m ∈ Λ i j) →
    ∑ i ∈ range (p + 1), ∑ j ∈ range (2 ^ i),
      (∑ q, Model.graphCost (ℓ i j) (Λ i j) (ts q) + cutCost (Λ i j).card) ≤
        C * (2 ^ p + 2) ^ 3 * k := by
  sorry

/-- **Fig. 6.** `B[0, 17] = 16` on the tree of the figure. -/
theorem fig6_bad : Model.bad (Labelling.trivial (Fin 18)) Model.fig6Tree 0 17 = 16 := by
  sorry

end TreeQmcChallenge

end
