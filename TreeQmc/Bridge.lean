module

public import TreeQmc.Defs
public import TreeQmc.Complexity.Overall
public import TreeQmc.SinglyLabeled

/-!
# The definitions of the Challenge agree with the library's

`TreeQmc.Defs` restates in Mathlib's vocabulary the definitions on gene trees that the Challenge
uses (the namespace `TreeQmc.Model`). Here `Model.GeneTree.toGeneTree` carries its gene trees to
`Phylogenetics.GeneTree`, bijectively, and every definition of `TreeQmc.Model` is the library's
on the image: the leaves, the clusters, the restrictions and the quartets displayed, the vertices,
the quartet trees and the edges of wQMC's quartet graph, the weights `B` and `G`, Algorithms 1-3
and the cost model.
-/

@[expose] public noncomputable section

namespace TreeQmc.Model

open Finset Phylogenetics

namespace GeneTree

variable {X : Type*}

/-- The gene tree of `Phylogenetics` with the same shape and leaves. -/
def toGeneTree : GeneTree X → Phylogenetics.GeneTree X
  | leaf x => .leaf x
  | node l r => .node l.toGeneTree r.toGeneTree

/-- The gene tree of the Challenge with the same shape and leaves. -/
def ofGeneTree : Phylogenetics.GeneTree X → GeneTree X
  | .leaf x => leaf x
  | .node l r => node (ofGeneTree l) (ofGeneTree r)

theorem ofGeneTree_toGeneTree (t : GeneTree X) : ofGeneTree t.toGeneTree = t := by
  sorry

theorem toGeneTree_ofGeneTree (t : Phylogenetics.GeneTree X) : (ofGeneTree t).toGeneTree = t := by
  sorry

@[simp]
theorem leaves_toGeneTree (t : GeneTree X) : t.toGeneTree.leaves = t.leaves := by
  sorry

theorem subtreeAt_toGeneTree (t : GeneTree X) (v : List Bool) :
    t.toGeneTree.subtreeAt v = (t.subtreeAt v).map toGeneTree := by
  sorry

@[simp]
theorem internalVertices_toGeneTree (t : GeneTree X) :
    t.toGeneTree.internalVertices = t.internalVertices := by
  sorry

variable [DecidableEq X]

@[simp]
theorem leafSet_toGeneTree (t : GeneTree X) : t.toGeneTree.leafSet = t.leafSet := by
  sorry

@[simp]
theorem clusters_toGeneTree (t : GeneTree X) : t.toGeneTree.clusters = t.clusters := by
  sorry

theorem restrict_toGeneTree (S : Finset X) (t : GeneTree X) :
    t.toGeneTree.restrict S = (t.restrict S).map toGeneTree := by
  sorry

@[simp]
theorem displays_toGeneTree (t : GeneTree X) (a b c e : X) :
    t.toGeneTree.Displays a b c e ↔ t.Displays a b c e := by
  sorry

@[simp]
theorem leafSetAt_toGeneTree (t : GeneTree X) (v : List Bool) :
    t.toGeneTree.leafSetAt v = t.leafSetAt v := by
  sorry

@[simp]
theorem leafSetAbove_toGeneTree (t : GeneTree X) (v : List Bool) :
    t.toGeneTree.leafSetAbove v = t.leafSetAbove v := by
  sorry

@[simp]
theorem addrOf_toGeneTree (t : GeneTree X) (x : X) : t.toGeneTree.addrOf x = t.addrOf x := by
  sorry

@[simp]
theorem lca_toGeneTree (t : GeneTree X) (x y : X) : t.toGeneTree.lca x y = t.lca x y := by
  sorry

@[simp]
theorem pathSum_toGeneTree (t : GeneTree X) (g : Finset X → ℝ) (v : List Bool) :
    t.toGeneTree.pathSum g v = t.pathSum g v := by
  sorry

end GeneTree

/-! ### Quartet trees and the quartet graph -/

/-- The quartet trees of the Challenge are those of `Phylogenetics`. -/
theorem isQuartetTree_iff {X : Type*} [DecidableEq X] (s : Finset (Finset X)) :
    IsQuartetTree s ↔ Phylogenetics.IsQuartetTree s := Iff.rfl

/-- The quartet tree of `Phylogenetics` with the same cherries. -/
def QuartetTree.toLib {X : Type*} [DecidableEq X] (q : QuartetTree X) : Phylogenetics.QuartetTree X :=
  ⟨q.val, q.property⟩

theorem separated_toLib {X : Type*} [DecidableEq X] (q : QuartetTree X) (a e : X) :
    Phylogenetics.Separated q.toLib a e ↔ Separated q a e := Iff.rfl

theorem taxa_toLib {X : Type*} [DecidableEq X] (q : QuartetTree X) :
    Phylogenetics.QuartetTree.taxa q.toLib = q.taxa := rfl

/-- The quartet trees of the Challenge and of `Phylogenetics` correspond. -/
def QuartetTree.equivLib {X : Type*} [DecidableEq X] : QuartetTree X ≃ Phylogenetics.QuartetTree X :=
  ⟨QuartetTree.toLib, fun q => ⟨q.val, q.property⟩, fun _ => rfl, fun _ => rfl⟩

theorem badEdge_eq {L : Type*} [Fintype L] [DecidableEq L] (w : Phylogenetics.QuartetTree L → ℝ)
    (X Y : L) : badEdge (fun q => w q.toLib) X Y = TreeQmc.badEdge w X Y := by
  sorry

theorem goodEdge_eq {L : Type*} [Fintype L] [DecidableEq L] (w : Phylogenetics.QuartetTree L → ℝ)
    (X Y : L) : goodEdge (fun q => w q.toLib) X Y = TreeQmc.goodEdge w X Y := by
  sorry

/-! ### The paper's definitions -/

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)

theorem quartetWeight_eq {k : ℕ} (ts : Fin k → GeneTree S) (q : QuartetTree L) :
    quartetWeight ℓ ts q = TreeQmc.quartetWeight ℓ (fun i => (ts i).toGeneTree) q.toLib := by
  sorry

theorem bad_eq (t : GeneTree S) (X Y : L) : bad ℓ t X Y = TreeQmc.bad ℓ t.toGeneTree X Y := by
  sorry

theorem good_eq (t : GeneTree S) (X Y : L) : good ℓ t X Y = TreeQmc.good ℓ t.toGeneTree X Y := by
  sorry

theorem leafCount_eq (t : GeneTree S) (v : List Bool) :
    leafCount t v = TreeQmc.leafCount t.toGeneTree v := by
  sorry

theorem prefixCount_eq (t : GeneTree S) (v : List Bool) :
    prefixCount t v = TreeQmc.prefixCount t.toGeneTree v := by
  sorry

theorem algorithm2_eq (t : GeneTree S) (X Y : L) :
    algorithm2 ℓ t X Y = TreeQmc.algorithm2 ℓ t.toGeneTree X Y := by
  sorry

theorem algorithm3_eq (t : GeneTree S) (B : L → L → ℝ) (X Y : L) :
    algorithm3 ℓ t B X Y = TreeQmc.algorithm3 ℓ t.toGeneTree B X Y := by
  sorry

theorem graphCost_eq (Λ : Finset L) (t : GeneTree S) :
    graphCost ℓ Λ t = TreeQmc.graphCost ℓ Λ t.toGeneTree := by
  sorry

theorem sum_treesOn_quartetWeight [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S) (q : Finset L) :
    ∑ r ∈ univ.filter (fun r : QuartetTree L => r.taxa = q), quartetWeight ℓ ts r =
      ∑ r ∈ treesOn q, TreeQmc.quartetWeight ℓ (fun i => (ts i).toGeneTree) r := by
  sorry

end TreeQmc.Model
