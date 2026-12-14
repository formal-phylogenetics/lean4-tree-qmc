module

public import TreeQmc.Defs
public import Mathlib.Tactic.NormNum

/-!
# Nonuniform normalization: importance values from the divide phase (Eq. 5)

Han, Molloy 2023, Methods, "TREE-QMC: quartet weight normalization": "artificial taxon `Z`
represents species `Z = {0, 6, 7, 9}` but species 0 and 9 were previously labeled by artificial
taxon `X`. This relationship can be represented as the rooted 'phylogenetic' tree `T_Z` given by
Newick string: `(6, 7, (0, 9)X)Z`. We use `T_Z` to assign importance values to all species `z ∈ Z`,
specifically

  `I(z) = ∏_{v ∈ path(T_Z, z)} 1 / outdegree(v)`,     (5)

where `path(T_Z, z)` contains the vertices on the path in `T_Z` from the root to the leaf labeled
`z`, excluding the leaf. [...] By construction, `∑_{z ∈ Z} I(z) = 1`."

* `RTree` (in `TreeQmc.Defs`): rooted trees whose vertices may have any number of children, with
  species at the leaves; `RTree.WellFormed`: every internal vertex has a child;
  `RTree.outdegrees T z`: the out-degrees of the vertices of `path(T, z)`, from the root down;
  `RTree.importance`: Eq. 5.
* `RTree.sum_importance` (`main:eq5-sum`): the importance values of the leaves sum to 1.
* `main_eq5_example`: `I(6) = I(7) = 1/3` and `I(0) = I(9) = 1/6` for `(6, 7, (0, 9)X)Z`.
-/

@[expose] public noncomputable section

namespace TreeQmc

namespace RTree

variable {S : Type*} [DecidableEq S]

/-- Eq. 5 as a product over the out-degrees. -/
private lemma lbl_importance_eq (T : RTree S) (z : S) :
    T.importance z = ((T.outdegrees z).map fun d : ℕ => ((d : ℝ))⁻¹).prod := rfl

/-- A leaf that is not in the tree has no vertex on its path, so its importance is `1`. -/
private lemma lbl_importance_of_not_mem {T : RTree S} {z : S} (h : z ∉ T.leaves) :
    T.importance z = 1 := by
  rw [lbl_importance_eq]
  cases T with
  | leaf w => simp [outdegrees]
  | node cs => simp [outdegrees, h]

/-- At a node with children `cs`, the importance of a leaf `z` is `1 / |cs|` times the product of
its importances in the children. -/
private lemma lbl_importance_node {cs : List (RTree S)} {z : S} (h : z ∈ (node cs).leaves) :
    (node cs).importance z = (cs.length : ℝ)⁻¹ * (cs.map fun c => c.importance z).prod := by
  rw [lbl_importance_eq, outdegrees]
  simp [h, List.map_flatten, List.prod_flatten, List.map_map, lbl_importance_eq, Function.comp_def]

/-- The importance of a leaf `z` of the child `c` in the children `cs`, whose leaves are distinct,
is its importance in `c`: in every other child, `z` is not a leaf. -/
private lemma lbl_prod_importance {cs : List (RTree S)} (hnd : (cs.map leaves).flatten.Nodup)
    {c : RTree S} (hc : c ∈ cs) {z : S} (hz : z ∈ c.leaves) :
    (cs.map fun c => c.importance z).prod = c.importance z := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    rw [List.map_cons, List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨-, hnd, hdisj⟩ := hnd
    rw [List.map_cons, List.prod_cons]
    by_cases hd : c = d
    · subst hd
      have : ∀ e ∈ ds, e.importance z = 1 := fun e he =>
        lbl_importance_of_not_mem fun hze =>
          hdisj z hz z (List.mem_flatten.2 ⟨e.leaves, List.mem_map_of_mem he, hze⟩) rfl
      rw [List.map_congr_left this, List.map_const', List.prod_replicate, one_pow, mul_one]
    · have hc' : c ∈ ds := (List.mem_cons.1 hc).resolve_left hd
      have hzd : z ∉ d.leaves := fun hzd =>
        hdisj z hzd z (List.mem_flatten.2 ⟨c.leaves, List.mem_map_of_mem hc', hz⟩) rfl
      rw [lbl_importance_of_not_mem hzd, one_mul, ih hnd hc']

/-- `main:eq5-sum`: "By construction, `∑_{z ∈ Z} I(z) = 1`", for a tree with distinct leaf labels in
which every internal vertex has a child. -/
theorem sum_importance {T : RTree S} (hT : T.WellFormed) (hnd : T.leaves.Nodup) :
    (T.leaves.map T.importance).sum = 1 := by
  match T, hT, hnd with
  | leaf z, _, _ => simp [leaves, importance, outdegrees]
  | node cs, hT, hnd =>
    -- At a node with `d` children, each leaf's importance is `1 / d` times its importance in its
    -- child, and the importances in each child sum to `1`.
    rw [WellFormed] at hT
    obtain ⟨hne, hcs⟩ := hT
    have hl : (node cs).leaves = (cs.map leaves).flatten := by rw [leaves]
    have hnd' : (cs.map leaves).flatten.Nodup := hl ▸ hnd
    have hchild : ∀ c ∈ cs,
        (c.leaves.map (node cs).importance).sum = (cs.length : ℝ)⁻¹ := by
      intro c hc
      have hcnd : c.leaves.Nodup :=
        (List.nodup_flatten.1 hnd').1 _ (List.mem_map_of_mem hc)
      have : ∀ z ∈ c.leaves, (node cs).importance z = (cs.length : ℝ)⁻¹ * c.importance z := by
        intro z hz
        have hz' : z ∈ (node cs).leaves :=
          hl ▸ List.mem_flatten.2 ⟨c.leaves, List.mem_map_of_mem hc, hz⟩
        rw [lbl_importance_node hz', lbl_prod_importance hnd' hc hz]
      have ih := sum_importance (hcs c hc) hcnd
      rw [List.map_congr_left this, List.sum_map_mul_left, ih, mul_one]
    have hlen : (cs.length : ℝ) ≠ 0 := by
      exact_mod_cast List.length_pos_iff.2 hne |>.ne'
    rw [hl, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [List.map_congr_left (fun c hc => hchild c hc), List.map_const', List.sum_replicate,
      nsmul_eq_mul, mul_inv_cancel₀ hlen]
termination_by sizeOf T
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [node.sizeOf_spec]
  omega

end RTree

/-- `main:eq5-example`: "Continuing the example, `I(6) = I(7) = 1/3` and `I(0) = I(9) = 1/3 · 1/2 =
1/6`." -/
theorem main_eq5_example :
    exampleTZ.importance 6 = 1 / 3 ∧ exampleTZ.importance 7 = 1 / 3 ∧
      exampleTZ.importance 0 = 1 / 6 ∧ exampleTZ.importance 9 = 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [exampleTZ, RTree.importance, RTree.outdegrees, RTree.leaves] <;> norm_num

end TreeQmc
