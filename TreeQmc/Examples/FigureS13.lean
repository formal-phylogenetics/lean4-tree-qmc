module

public import TreeQmc.Correctness

/-!
# Figs. S13 and S14: `B_v` with artificial taxa

Han, Molloy 2023, Supplemental Materials, Figs. S13 and S14. Both figures draw one gene tree, with
the singletons `1, 7, 11, 14` and the artificial taxa `X` (six leaves, `X₁, …, X₆`), `Y` (four,
`Y₁, …, Y₄`) and `Z` (four, two of them printed `Z₃`), every importance value 1. Read from the
figures, with `v` the vertex marked there:

* the root has the children `(X₅, Z, v)` (that is, the vertex with children the cherry `(X₅, Z)` and
  `v`) and the cherry `(11, X₆)`;
* `v.left` has the children `((((1, X₁), Y₁), Z₁), (X₂, (Y₂, Z₂)))` and `(7, X₃)`;
* `v.right` is `(Y₃, (Y₄, (Z₃, (14, X₄))))`.

The species are numbered `0, …, 17`: `1 ↦ 0`, `7 ↦ 1`, `11 ↦ 2`, `14 ↦ 3`, `X₁, …, X₆ ↦ 4, …, 9`,
`Y₁, …, Y₄ ↦ 10, …, 13`, `Z₁, Z₂ ↦ 14, 15`, the `Z₃` below `v.right` `↦ 16`, the `Z₃` above `v` `↦ 17`.

The tables give, at `v.left.left` (Fig. S13), `v.left` (Fig. S14) and `v.right` (both), `c` for the
singletons (column 0) and for `X, Y, Z`, the prefixes `p₀, p_X, p_Y, p_Z`, the triplet counts
`f_{D,0}, f_{D,X}, f_{D,Y}, f_{D,Z}` for `D = X, Y, Z`, and `G₁, G₂`. Every printed value agrees
with the tree but `p_Z[v.right]`: printed `19`, it is `18` (`figS13_pZ`).
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset Phylogenetics GeneTree

/-- The labels of Figs. S13 and S14: the singletons `1, 7, 11, 14` and the artificial taxa
`X, Y, Z`. -/
inductive S13Label
  | s1 | s7 | s11 | s14 | X | Y | Z
  deriving DecidableEq

/-- The labels of the species `0, …, 17`. -/
def s13Label : Fin 18 → S13Label
  | 0 => .s1 | 1 => .s7 | 2 => .s11 | 3 => .s14
  | 4 => .X | 5 => .X | 6 => .X | 7 => .X | 8 => .X | 9 => .X
  | 10 => .Y | 11 => .Y | 12 => .Y | 13 => .Y
  | _ => .Z

/-- The labelling of Figs. S13 and S14, without normalization. -/
def s13Labelling : Labelling (Fin 18) S13Label :=
  ⟨s13Label, fun D => match D with | .X => true | .Y => true | .Z => true | _ => false, fun _ => 1⟩

/-- The gene tree of Figs. S13 and S14. -/
def s13Tree : GeneTree (Fin 18) :=
  .node
    (.node (.node (.leaf 8) (.leaf 17))
      (.node
        (.node
          (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 10)) (.leaf 14))
            (.node (.leaf 5) (.node (.leaf 11) (.leaf 15))))
          (.node (.leaf 1) (.leaf 6)))
        (.node (.leaf 12) (.node (.leaf 13) (.node (.leaf 16) (.node (.leaf 3) (.leaf 7)))))))
    (.node (.leaf 2) (.leaf 9))

/-- The vertex `v` of the figures. -/
def s13v : List Bool := [false, true]

/-- `figS13:example`: the table `data[v.left.left]` of Fig. S13: `c = 1, 2, 2, 2`, `G₁ = 6`,
`G₂ = 12`. -/
theorem figS13_left_left :
    let s := s13Tree.leafSetAt (s13v ++ [false, false])
    c0 s13Labelling s = 1 ∧ cnt s13Labelling .X s = 2 ∧ cnt s13Labelling .Y s = 2 ∧
      cnt s13Labelling .Z s = 2 ∧ G1 s13Labelling s = 6 ∧ G2 s13Labelling s = 12 := by
  sorry

/-- `figS13:example`, `figS14:example`: the table `data[v.right]` of Figs. S13 and S14, but `p_Z`
(`figS13_pZ`): `c = 1, 1, 2, 1`; `p₀ = 33`, `p_X = 13`, `p_Y = 19`; `f_{X,0} = 0`, `f_{X,Y} = 0`,
`f_{X,Z} = 0`; `f_{Y,0} = 6`, `f_{Y,X} = 2`, `f_{Y,Z} = 2`; `f_{Z,0} = 1`, `f_{Z,X} = 0`,
`f_{Z,Y} = 1`; `G₁ = 4`, `G₂ = 6`. -/
theorem figS13_right :
    let ℓ := s13Labelling
    let u := s13v ++ [true]
    let s := s13Tree.leafSetAt u
    (c0 ℓ s = 1 ∧ cnt ℓ .X s = 1 ∧ cnt ℓ .Y s = 2 ∧ cnt ℓ .Z s = 1) ∧
      (p0 ℓ s13Tree u = 33 ∧ pY ℓ s13Tree .X u = 13 ∧ pY ℓ s13Tree .Y u = 19) ∧
      (fY0 ℓ s13Tree .X u = 0 ∧ fYX ℓ s13Tree .X .Y u = 0 ∧ fYX ℓ s13Tree .X .Z u = 0) ∧
      (fY0 ℓ s13Tree .Y u = 6 ∧ fYX ℓ s13Tree .Y .X u = 2 ∧ fYX ℓ s13Tree .Y .Z u = 2) ∧
      (fY0 ℓ s13Tree .Z u = 1 ∧ fYX ℓ s13Tree .Z .X u = 0 ∧ fYX ℓ s13Tree .Z .Y u = 1) ∧
      G1 ℓ s = 4 ∧ G2 ℓ s = 6 := by
  sorry

/-- `figS13:example`: the printed `p_Z[v.right] = 19` does not hold for the tree of the figures, where
`p_Z[v.right] = 18`. -/
theorem figS13_pZ : pY s13Labelling s13Tree .Z (s13v ++ [true]) = 18 ∧
    pY s13Labelling s13Tree .Z (s13v ++ [true]) ≠ 19 := by
  sorry

/-- `figS13:example`: "`B_v[7, Y] = A_v[7, Y] + L_v[7, Y] + R_v[7, Y] = 2 · 5 + 2 · 8 + 6 = 32`", with
`A_v[7, Y] = c_Y[v.right] g_Y[v.above]`, `L_v[7, Y] = c_Y[v.right] (p_Y[7] - p_Y[v.left])` and
`R_v[7, Y] = f_{Y,0}[v.right]`. -/
theorem figS13_Bv :
    let ℓ := s13Labelling
    Av ℓ s13Tree s13v .s7 .Y = 2 * 5 ∧ Lv ℓ s13Tree s13v .s7 .Y = 2 * 8 ∧
      Rv ℓ s13Tree s13v .s7 .Y = 6 ∧ Bv ℓ s13Tree s13v .s7 .Y = 32 ∧
      cnt ℓ .Y (s13Tree.leafSetAt (s13v ++ [true])) = 2 ∧
      gY ℓ .Y (s13Tree.leafSetAbove s13v) = 5 ∧
      pY ℓ s13Tree .Y (s13Tree.addrOf 1) - pY ℓ s13Tree .Y (s13v ++ [false]) = 8 := by
  sorry

/-- `figS14:example`: the table `data[v.left]` of Fig. S14: `c = 2, 3, 2, 2`; `p₀ = 11`, `p_X = 5`,
`p_Y = 5`, `p_Z = 6`; `f_{X,0} = 13`, `f_{X,Y} = 3`, `f_{X,Z} = 3`; `f_{Y,0} = 7`, `f_{Y,X} = 1`,
`f_{Y,Z} = 4`; `f_{Z,0} = 9`, `f_{Z,X} = 2`, `f_{Z,Y} = 4`; `G₁ = 7`, `G₂ = 17`. -/
theorem figS14_left :
    let ℓ := s13Labelling
    let u := s13v ++ [false]
    let s := s13Tree.leafSetAt u
    (c0 ℓ s = 2 ∧ cnt ℓ .X s = 3 ∧ cnt ℓ .Y s = 2 ∧ cnt ℓ .Z s = 2) ∧
      (p0 ℓ s13Tree u = 11 ∧ pY ℓ s13Tree .X u = 5 ∧ pY ℓ s13Tree .Y u = 5 ∧
        pY ℓ s13Tree .Z u = 6) ∧
      (fY0 ℓ s13Tree .X u = 13 ∧ fYX ℓ s13Tree .X .Y u = 3 ∧ fYX ℓ s13Tree .X .Z u = 3) ∧
      (fY0 ℓ s13Tree .Y u = 7 ∧ fYX ℓ s13Tree .Y .X u = 1 ∧ fYX ℓ s13Tree .Y .Z u = 4) ∧
      (fY0 ℓ s13Tree .Z u = 9 ∧ fYX ℓ s13Tree .Z .X u = 2 ∧ fYX ℓ s13Tree .Z .Y u = 4) ∧
      G1 ℓ s = 7 ∧ G2 ℓ s = 17 := by
  sorry

/-- `figS14:example`: "`B_v[X, Y] = 6 + 6 + 6 = 18`" with `A_v[X, Y] = c_X[v.left] c_Y[v.right]
g_{X,Y}[v.above] = 3 · 2 · 1`, `L_v[X, Y] = c_Y[v.right] f_{X,Y}[v.left] = 2 · 3`,
`R_v[X, Y] = c_X[v.left] f_{Y,X}[v.right] = 3 · 2`; and "`B_v[Y, X] = 2 + 1 + 0 = 3`". (The caption's
`c_X[v.right] c_Y[v.right] g_{X,Y}[v.above] = 6` has `v.right` for `v.left`: it is `1 · 2 · 1 = 2`.) -/
theorem figS14_Bv :
    let ℓ := s13Labelling
    Av ℓ s13Tree s13v .X .Y = 3 * 2 * 1 ∧ Lv ℓ s13Tree s13v .X .Y = 2 * 3 ∧
      Rv ℓ s13Tree s13v .X .Y = 3 * 2 ∧ Bv ℓ s13Tree s13v .X .Y = 18 ∧
      gXY ℓ .X .Y (s13Tree.leafSetAbove s13v) = 1 ∧
      Av ℓ s13Tree s13v .Y .X = 2 ∧ Lv ℓ s13Tree s13v .Y .X = 1 ∧ Rv ℓ s13Tree s13v .Y .X = 0 ∧
      Bv ℓ s13Tree s13v .Y .X = 3 ∧
      cnt ℓ .X (s13Tree.leafSetAt (s13v ++ [true])) * cnt ℓ .Y (s13Tree.leafSetAt (s13v ++ [true])) *
        gXY ℓ .X .Y (s13Tree.leafSetAbove s13v) = 2 := by
  sorry

end TreeQmc
