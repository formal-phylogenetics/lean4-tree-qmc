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
  induction t with
  | leaf x => rfl
  | node l r ihl ihr => simp only [toGeneTree, ofGeneTree, ihl, ihr]

theorem toGeneTree_ofGeneTree (t : Phylogenetics.GeneTree X) : (ofGeneTree t).toGeneTree = t := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr => simp only [toGeneTree, ofGeneTree, ihl, ihr]

@[simp]
theorem leaves_toGeneTree (t : GeneTree X) : t.toGeneTree.leaves = t.leaves := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr => simp only [toGeneTree, Phylogenetics.GeneTree.leaves, leaves, ihl, ihr]

theorem subtreeAt_toGeneTree (t : GeneTree X) (v : List Bool) :
    t.toGeneTree.subtreeAt v = (t.subtreeAt v).map toGeneTree := by
  induction t generalizing v with
  | leaf x => cases v <;> rfl
  | node l r ihl ihr =>
    rcases v with _ | ⟨_ | _, v⟩
    · rfl
    · exact ihl v
    · exact ihr v

@[simp]
theorem internalVertices_toGeneTree (t : GeneTree X) :
    t.toGeneTree.internalVertices = t.internalVertices := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
    simp only [toGeneTree, Phylogenetics.GeneTree.internalVertices, internalVertices, ihl, ihr]

/-- The longest common prefix of two lists of turns is the library's. -/
private theorem commonPrefix_eq : ∀ u w : List Bool,
    Phylogenetics.GeneTree.commonPrefix u w = commonPrefix u w
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: u, c :: w => by
    simp only [Phylogenetics.GeneTree.commonPrefix, commonPrefix, commonPrefix_eq u w]

variable [DecidableEq X]

@[simp]
theorem leafSet_toGeneTree (t : GeneTree X) : t.toGeneTree.leafSet = t.leafSet := by
  simp only [Phylogenetics.GeneTree.leafSet, leafSet, leaves_toGeneTree]

@[simp]
theorem clusters_toGeneTree (t : GeneTree X) : t.toGeneTree.clusters = t.clusters := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
    simp only [toGeneTree, Phylogenetics.GeneTree.clusters, clusters, leafSet_toGeneTree, ihl, ihr]

theorem restrict_toGeneTree (S : Finset X) (t : GeneTree X) :
    t.toGeneTree.restrict S = (t.restrict S).map toGeneTree := by
  induction t with
  | leaf x =>
    simp only [toGeneTree, Phylogenetics.GeneTree.restrict, restrict]
    split_ifs <;> rfl
  | node l r ihl ihr =>
    rw [toGeneTree, Phylogenetics.GeneTree.restrict, restrict, ihl, ihr]
    rcases l.restrict S with _ | l' <;> rcases r.restrict S with _ | r' <;> rfl

@[simp]
theorem displays_toGeneTree (t : GeneTree X) (a b c e : X) :
    t.toGeneTree.Displays a b c e ↔ t.Displays a b c e := by
  simp [Phylogenetics.GeneTree.Displays, Displays, restrict_toGeneTree]

@[simp]
theorem leafSetAt_toGeneTree (t : GeneTree X) (v : List Bool) :
    t.toGeneTree.leafSetAt v = t.leafSetAt v := by
  simp only [Phylogenetics.GeneTree.leafSetAt, leafSetAt, subtreeAt_toGeneTree]
  cases t.subtreeAt v <;> simp

@[simp]
theorem leafSetAbove_toGeneTree (t : GeneTree X) (v : List Bool) :
    t.toGeneTree.leafSetAbove v = t.leafSetAbove v := by
  simp only [Phylogenetics.GeneTree.leafSetAbove, leafSetAbove, leafSet_toGeneTree,
    leafSetAt_toGeneTree]

@[simp]
theorem addrOf_toGeneTree (t : GeneTree X) (x : X) : t.toGeneTree.addrOf x = t.addrOf x := by
  induction t with
  | leaf y => rfl
  | node l r ihl ihr =>
    simp only [toGeneTree, Phylogenetics.GeneTree.addrOf, addrOf, leaves_toGeneTree, ihl, ihr]

@[simp]
theorem lca_toGeneTree (t : GeneTree X) (x y : X) : t.toGeneTree.lca x y = t.lca x y := by
  simp only [Phylogenetics.GeneTree.lca, lca, addrOf_toGeneTree, commonPrefix_eq]

@[simp]
theorem pathSum_toGeneTree (t : GeneTree X) (g : Finset X → ℝ) (v : List Bool) :
    t.toGeneTree.pathSum g v = t.pathSum g v := by
  simp only [Phylogenetics.GeneTree.pathSum, pathSum, leafSetAt_toGeneTree]
  rfl

end GeneTree

/-! ### Quartet trees and the quartet graph -/

/-- The quartet trees of the Challenge are those of `Phylogenetics`. -/
theorem isQuartetTree_iff {X : Type*} [DecidableEq X] (s : Finset (Finset X)) :
    IsQuartetTree s ↔ Phylogenetics.IsQuartetTree s := Iff.rfl

/-- The quartet tree of `Phylogenetics` with the same cherries. -/
def QuartetTree.toLib {X : Type*} [DecidableEq X] (q : QuartetTree X) :
    Phylogenetics.QuartetTree X :=
  ⟨q.val, q.property⟩

theorem separated_toLib {X : Type*} [DecidableEq X] (q : QuartetTree X) (a e : X) :
    Phylogenetics.Separated q.toLib a e ↔ Separated q a e := Iff.rfl

theorem taxa_toLib {X : Type*} [DecidableEq X] (q : QuartetTree X) :
    Phylogenetics.QuartetTree.taxa q.toLib = q.taxa := rfl

/-- The quartet trees of the Challenge and of `Phylogenetics` correspond. -/
def QuartetTree.equivLib {X : Type*} [DecidableEq X] :
    QuartetTree X ≃ Phylogenetics.QuartetTree X :=
  ⟨QuartetTree.toLib, fun q => ⟨q.val, q.property⟩, fun _ => rfl, fun _ => rfl⟩

theorem badEdge_eq {L : Type*} [Fintype L] [DecidableEq L] (w : Phylogenetics.QuartetTree L → ℝ)
    (X Y : L) :
    badEdge (fun q => w q.toLib) X Y = Phylogenetics.Amalgamation.badEdge w X Y := by
  exact Fintype.sum_equiv QuartetTree.equivLib _ _ fun _ => rfl

theorem goodEdge_eq {L : Type*} [Fintype L] [DecidableEq L] (w : Phylogenetics.QuartetTree L → ℝ)
    (X Y : L) :
    goodEdge (fun q => w q.toLib) X Y = Phylogenetics.Amalgamation.goodEdge w X Y := by
  exact Fintype.sum_equiv QuartetTree.equivLib _ _ fun _ => rfl

/-! ### The paper's definitions -/

variable {S L : Type*} [DecidableEq S] [DecidableEq L] (ℓ : Labelling S L)

theorem quartetWeight_eq {k : ℕ} (ts : Fin k → GeneTree S) (q : QuartetTree L) :
    quartetWeight ℓ ts q = TreeQmc.quartetWeight ℓ (fun i => (ts i).toGeneTree) q.toLib := by
  simp only [quartetWeight, TreeQmc.quartetWeight, GeneTree.leafSet_toGeneTree,
    GeneTree.displays_toGeneTree]
  rfl

theorem bad_eq (t : GeneTree S) (X Y : L) : bad ℓ t X Y = TreeQmc.bad ℓ t.toGeneTree X Y := by
  simp only [bad, TreeQmc.bad, GeneTree.leafSet_toGeneTree, GeneTree.displays_toGeneTree]

theorem good_eq (t : GeneTree S) (X Y : L) : good ℓ t X Y = TreeQmc.good ℓ t.toGeneTree X Y := by
  simp only [good, TreeQmc.good, GeneTree.leafSet_toGeneTree, GeneTree.displays_toGeneTree]

theorem leafCount_eq (t : GeneTree S) (v : List Bool) :
    leafCount t v = TreeQmc.leafCount t.toGeneTree v := by
  simp only [leafCount, TreeQmc.leafCount, GeneTree.leafSetAt_toGeneTree]

theorem prefixCount_eq (t : GeneTree S) (v : List Bool) :
    prefixCount t v = TreeQmc.prefixCount t.toGeneTree v := by
  simp only [prefixCount, TreeQmc.prefixCount, GeneTree.pathSum_toGeneTree]

/-- Algorithm 1's preorder table is the library's. -/
private theorem prefixTable_eq (g : Finset S → ℝ) (t : GeneTree S) (acc : ℝ) (v : List Bool) :
    prefixTable g t acc v = TreeQmc.prefixTable g t.toGeneTree acc v := by
  induction t generalizing acc v with
  | leaf x => cases v <;> rfl
  | node l r ihl ihr =>
    rcases v with _ | ⟨_ | _, v⟩
    · rfl
    · show prefixTable g l (acc + g r.leafSet) v =
        TreeQmc.prefixTable g l.toGeneTree (acc + g r.toGeneTree.leafSet) v
      rw [ihl, GeneTree.leafSet_toGeneTree]
    · show prefixTable g r (acc + g l.leafSet) v =
        TreeQmc.prefixTable g r.toGeneTree (acc + g l.toGeneTree.leafSet) v
      rw [ihr, GeneTree.leafSet_toGeneTree]

/-- Algorithm 1's postorder recurrence is the library's. -/
private theorem tripletRec_eq (c g : Finset S → ℝ) (t : GeneTree S) :
    tripletRec c g t = TreeQmc.tripletRec c g t.toGeneTree := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
    simp only [tripletRec, TreeQmc.tripletRec, GeneTree.toGeneTree, GeneTree.leafSet_toGeneTree,
      ihl, ihr]

private theorem tripletTable_eq (c g : Finset S → ℝ) (t : GeneTree S) (v : List Bool) :
    tripletTable c g t v = TreeQmc.tripletTable c g t.toGeneTree v := by
  simp only [tripletTable, TreeQmc.tripletTable, GeneTree.subtreeAt_toGeneTree]
  cases t.subtreeAt v <;> simp [tripletRec_eq]

private theorem labelsAt_eq (t : GeneTree S) (v : List Bool) :
    labelsAt ℓ t v = TreeQmc.labelsAt ℓ t.toGeneTree v := by
  simp only [labelsAt, TreeQmc.labelsAt, GeneTree.leafSetAt_toGeneTree]

private theorem alg2Step_eq (t : GeneTree S) (v : List Bool) (X Y : L) :
    alg2Step ℓ t v X Y = TreeQmc.alg2Step ℓ t.toGeneTree v X Y := by
  rcases hX : ℓ.isArt X <;> rcases hY : ℓ.isArt Y <;>
    simp only [alg2Step, TreeQmc.alg2Step, hX, hY, GeneTree.leafSetAt_toGeneTree,
      GeneTree.leafSetAbove_toGeneTree, GeneTree.addrOf_toGeneTree, tripletTable_eq,
      prefixTable_eq]

theorem algorithm2_eq (t : GeneTree S) (X Y : L) :
    algorithm2 ℓ t X Y = TreeQmc.algorithm2 ℓ t.toGeneTree X Y := by
  simp only [algorithm2, TreeQmc.algorithm2, GeneTree.internalVertices_toGeneTree, labelsAt_eq,
    alg2Step_eq]

theorem algorithm3_eq (t : GeneTree S) (B : L → L → ℝ) (X Y : L) :
    algorithm3 ℓ t B X Y = TreeQmc.algorithm3 ℓ t.toGeneTree B X Y := by
  rcases hX : ℓ.isArt X <;> rcases hY : ℓ.isArt Y <;>
    simp only [algorithm3, TreeQmc.algorithm3, hX, hY, GeneTree.leafSet_toGeneTree]

theorem graphCost_eq (Λ : Finset L) (t : GeneTree S) :
    graphCost ℓ Λ t = TreeQmc.graphCost ℓ Λ t.toGeneTree := by
  simp only [graphCost, TreeQmc.graphCost, preprocessingCost, TreeQmc.preprocessingCost,
    alg2Iterations, TreeQmc.alg2Iterations, GeneTree.internalVertices_toGeneTree,
    GeneTree.leaves_toGeneTree, labelsAt_eq]

theorem sum_treesOn_quartetWeight [Fintype L] {k : ℕ} (ts : Fin k → GeneTree S) (q : Finset L) :
    ∑ r ∈ univ.filter (fun r : QuartetTree L => r.taxa = q), quartetWeight ℓ ts r =
      ∑ r ∈ treesOn q, TreeQmc.quartetWeight ℓ (fun i => (ts i).toGeneTree) r := by
  refine Finset.sum_equiv QuartetTree.equivLib (fun r => ?_) (fun r _ => quartetWeight_eq ℓ ts r)
  simp only [mem_filter, mem_univ, true_and, treesOn]
  rfl

end TreeQmc.Model
