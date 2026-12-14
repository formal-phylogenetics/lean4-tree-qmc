module

public import TreeQmc.Defs
public import Mathlib.Tactic.Ring

/-!
# The labels of a subproblem, and the modified binomial coefficients

Han, Molloy 2023, Methods, "Computing the bad edges given a multilabeled gene tree" and
"Normalizing quartet weights while computing the bad edges"; Supplemental Materials, Sections 5.1
to 5.3.

At each step of the divide phase, every species has a label in the current subproblem: itself (a
*singleton*) or the *artificial taxon* that stands for the species on the other side of an earlier
bipartition. Relabelling its leaves makes a gene tree multilabeled. Every species `m` also has an
importance value `I(m)`; singletons have importance 1.

* `Labelling` (in `TreeQmc.Defs`): the labels, which of them are artificial taxa, and the
  importance values; `Labelling.IsValid`: a singleton labels one species, of importance 1.
* For a set `s` of species (the leaves below a vertex `v`, or above it): `c0` (`c₀[v]`, the number
  of species labelled by singletons), `cnt D` (`c_D[v]`, the sum of the importance values of the
  species labelled `D`), `artIn` (`A(v)`), `G1`, `G2`.
* The modified binomial coefficients: `g0` (Eq. 11), `gY` (Supplement, Eq. 4), `gXY`
  (Supplement, Section 5.3). These definitions are in `TreeQmc.Defs`, which the Challenge copies.
* `pairWeight E s`: the total weight `I(z) I(w)` of the pairs `{z, w}` of species of `s` with
  distinct labels outside `E`.
* `lemma1`: `pairWeight ∅ s = g0 s` (**Lemma 1**); `pairWeight_singleton_eq_gY` and
  `pairWeight_pair_eq_gXY`: the same for `gY` and `gXY`, as the proof of Lemma 4 uses them.
-/

@[expose] public noncomputable section

namespace TreeQmc

open Finset

variable {S L : Type*} [DecidableEq S] [DecidableEq L]

namespace Labelling

/-- The labelling of a singly labeled gene tree is valid. -/
theorem isValid_trivial : (trivial S).IsValid := by
  sorry

end Labelling

variable (ℓ : Labelling S L)

/-! ### Lemma 1 -/

/-- **Lemma 1** (`supp:lem1`; main text, Eq. 14). The total weight of the pairs of species of `s`
with distinct labels is the modified binomial coefficient: `∑_{z, w ∈ L(u) : Z ≠ W} I(z) I(w) =
g₀[u]`. The three terms of Eq. 11 are the pairs of two singletons, of a singleton and an
artificial taxon, and of two artificial taxa. -/
theorem lemma1 {ℓ : Labelling S L} (hℓ : ℓ.IsValid) (s : Finset S) :
    pairWeight ℓ ∅ s = g0 ℓ s := by
  sorry

/-- `supp:eq:4`: the pairs with labels other than the artificial taxon `Y` have total weight `g_Y`
(Supplement, Eq. 4, as the proof of Lemma 4 uses it: "`Y` must be excluded when `Z` and `W` are selected, and
thus `g_Y[u]` is used instead of `g₀[u]`"). -/
theorem pairWeight_singleton_eq_gY {ℓ : Labelling S L} (hℓ : ℓ.IsValid) {Y : L}
    (hY : ℓ.isArt Y = true) (s : Finset S) :
    pairWeight ℓ {Y} s = gY ℓ Y s := by
  sorry

/-- `supp:gXY`: the pairs with labels other than the artificial taxa `X ≠ Y` have total weight
`g_{X,Y}`
(Supplement, Section 5.3 and the proof of Lemma 4). -/
theorem pairWeight_pair_eq_gXY {ℓ : Labelling S L} (hℓ : ℓ.IsValid) {X Y : L}
    (hX : ℓ.isArt X = true) (hY : ℓ.isArt Y = true) (hXY : X ≠ Y) (s : Finset S) :
    pairWeight ℓ {X, Y} s = gXY ℓ X Y s := by
  sorry

/-- Excluding a label that labels no species of `s` changes nothing. -/
theorem pairWeight_insert_of_not_mem {E : Finset L} {D : L} {s : Finset S}
    (hD : ∀ m ∈ s, ℓ.label m ≠ D) : pairWeight ℓ (insert D E) s = pairWeight ℓ E s := by
  sorry

/-! ### The counts above a vertex -/

/-- `main:above`: the singletons above a vertex are those of the whole tree but the ones below it:
"the number of singletons above `v` is `a - c₀[v]`". -/
theorem c0_sdiff {s s' : Finset S} (h : s' ⊆ s) : c0 ℓ (s \ s') = c0 ℓ s - c0 ℓ s' := by
  sorry

/-- `main:above`: "the number of leaves above `v` labeled by each artificial taxon `D` is
`|D| - c_D[v]`", here with the importance values. -/
theorem cnt_sdiff (D : L) {s s' : Finset S} (h : s' ⊆ s) :
    cnt ℓ D (s \ s') = cnt ℓ D s - cnt ℓ D s' := by
  sorry

end TreeQmc
