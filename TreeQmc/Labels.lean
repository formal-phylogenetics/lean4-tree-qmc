module

public import TreeQmc.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Cast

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

set_option linter.unusedSectionVars false in
/-- The labelling of a singly labeled gene tree is valid. -/
theorem isValid_trivial : (trivial S).IsValid :=
  ⟨fun _ _ _ h => h, fun _ _ => rfl⟩

end Labelling

variable (ℓ : Labelling S L)

/-! ### Lemma 1 -/

omit [DecidableEq S] in
/-- The ordered pairs of species of `U` with distinct labels: the square of the total importance of
`U`, less the squares of the totals of each label. -/
private lemma lbl_sum_label_ne (U : Finset S) :
    ∑ z ∈ U, ∑ w ∈ U, (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) =
      (∑ m ∈ U, ℓ.imp m) ^ 2 -
        ∑ D ∈ U.image ℓ.label, (∑ m ∈ U with ℓ.label m = D, ℓ.imp m) ^ 2 := by
  have h1 : ∀ z w, (if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0) =
      ℓ.imp z * ℓ.imp w - if ℓ.label z = ℓ.label w then ℓ.imp z * ℓ.imp w else 0 := by
    intro z w
    split_ifs <;> simp_all
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  · rw [sq, Finset.sum_mul_sum]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := ℓ.label) (t := U.image ℓ.label)
      (fun z hz => mem_image_of_mem _ hz)]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mul_sum, Finset.sum_filter, (mem_filter.1 hz).2]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : ℓ.label w = D
    · simp [h]
    · simp [h, Ne.symm h]

omit [DecidableEq S] in
/-- A label that is an artificial taxon of no species of `s` has the count `0`. -/
private lemma lbl_cnt_eq_zero {D : L} (hD : ℓ.isArt D = true) {s : Finset S}
    (h : D ∉ artIn ℓ s) : cnt ℓ D s = 0 := by
  refine Finset.sum_eq_zero fun m hm => absurd ?_ h
  obtain ⟨hms, rfl⟩ := mem_filter.1 hm
  exact mem_image_of_mem _ (mem_filter.2 ⟨hms, hD⟩)

omit [DecidableEq S] in
/-- Leaving out the artificial taxon `D` from a sum of a function of the counts. -/
private lemma lbl_sum_erase_cnt (f : ℝ → ℝ) (hf : f 0 = 0) {D : L} (hD : ℓ.isArt D = true)
    {s : Finset S} {A : Finset L} (hA : D ∈ artIn ℓ s → D ∈ A) :
    ∑ x ∈ A.erase D, f (cnt ℓ x s) = ∑ x ∈ A, f (cnt ℓ x s) - f (cnt ℓ D s) := by
  by_cases h : D ∈ A
  · exact Finset.sum_erase_eq_sub h
  · rw [Finset.erase_eq_of_notMem h, lbl_cnt_eq_zero ℓ hD (fun h' => h (hA h')), hf, sub_zero]

/-- The proof of Lemma 1, for the pairs with labels outside a set `E` of artificial taxa: the pairs
of two singletons give `C(c₀, 2)`, those of a singleton and an artificial taxon `c₀ G₁`, and those
of two artificial taxa `(G₁² - G₂) / 2`, where `G₁` and `G₂` are taken over the artificial taxa
outside `E`. -/
private lemma lbl_pairWeight_eq {ℓ : Labelling S L} (hℓ : ℓ.IsValid) {E : Finset L}
    (hE : ∀ D ∈ E, ℓ.isArt D = true) (s : Finset S) :
    pairWeight ℓ E s =
      ((c0 ℓ s).choose 2 : ℝ) + c0 ℓ s * ∑ D ∈ artIn ℓ s \ E, cnt ℓ D s +
        ((∑ D ∈ artIn ℓ s \ E, cnt ℓ D s) ^ 2 - ∑ D ∈ artIn ℓ s \ E, cnt ℓ D s ^ 2) / 2 := by
  -- `S(u)`, the species labelled by singletons, and `A(u)`, those labelled by artificial taxa
  -- outside `E`.
  set SS := s.filter fun m => ℓ.isArt (ℓ.label m) = false with hSS
  set A := s.filter fun m => ℓ.isArt (ℓ.label m) = true ∧ ℓ.label m ∉ E with hA
  set F : S → S → ℝ := fun z w => if ℓ.label z ≠ ℓ.label w then ℓ.imp z * ℓ.imp w else 0
    with hF
  have hsplit : ∑ z ∈ s, ∑ w ∈ s,
      (if ℓ.label z ≠ ℓ.label w ∧ ℓ.label z ∉ E ∧ ℓ.label w ∉ E then ℓ.imp z * ℓ.imp w else 0) =
      ∑ z ∈ SS ∪ A, ∑ w ∈ SS ∪ A, F z w := by
    have hT : SS ∪ A = s.filter fun m => ℓ.label m ∉ E := by
      rw [hSS, hA, ← Finset.filter_or]
      refine Finset.filter_congr fun m _ => ?_
      cases h : ℓ.isArt (ℓ.label m)
      · exact ⟨fun _ hm => by simp [hE _ hm] at h, fun _ => Or.inl rfl⟩
      · simp
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_filter]
    by_cases hz : ℓ.label z ∈ E
    · simp [hz]
    · simp only [hz, not_false_eq_true, ite_true, true_and]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : ℓ.label w ∈ E <;> simp [hF, hw]
  have hdisj : Disjoint SS A := by
    rw [hSS, hA]
    exact Finset.disjoint_filter.2 fun m _ h1 h2 => by simp [h1] at h2
  -- The pairs of two singletons: `Z ≠ W` exactly when `z ≠ w`, and `I(z) = I(w) = 1`.
  have hSS2 : ∑ z ∈ SS, ∑ w ∈ SS, F z w = (c0 ℓ s : ℝ) * ((c0 ℓ s : ℝ) - 1) := by
    have h : ∀ z ∈ SS, ∑ w ∈ SS, F z w = (c0 ℓ s : ℝ) - 1 := by
      intro z hz
      have hz' := (mem_filter.1 hz).2
      have : ∀ w ∈ SS, F z w = if z ≠ w then 1 else 0 := by
        intro w hw
        have hw' := (mem_filter.1 hw).2
        by_cases hzw : z = w
        · simp [hF, hzw]
        · have hl : ℓ.label z ≠ ℓ.label w := fun h => hzw (hℓ.eq_of_label_eq z w hz' h)
          simp [hF, hl, hzw, hℓ.imp_eq_one z hz', hℓ.imp_eq_one w hw']
      rw [Finset.sum_congr rfl this, Finset.sum_boole, Finset.filter_ne,
        Finset.card_erase_of_mem hz, Nat.cast_sub (Finset.card_pos.2 ⟨z, hz⟩), Nat.cast_one]
      rfl
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    rfl
  -- The pairs of a singleton and an artificial taxon: their labels always differ.
  have hSA : ∑ z ∈ SS, ∑ w ∈ A, F z w = (c0 ℓ s : ℝ) * ∑ m ∈ A, ℓ.imp m := by
    have h : ∀ z ∈ SS, ∑ w ∈ A, F z w = ∑ m ∈ A, ℓ.imp m := by
      intro z hz
      have hz' := (mem_filter.1 hz).2
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw' := (mem_filter.1 hw).2.1
      have hl : ℓ.label z ≠ ℓ.label w := fun h => by simp [h, hw'] at hz'
      simp [hF, hl, hℓ.imp_eq_one z hz']
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hAS : ∑ z ∈ A, ∑ w ∈ SS, F z w = (∑ m ∈ A, ℓ.imp m) * (c0 ℓ s : ℝ) := by
    have h : ∀ z ∈ A, ∑ w ∈ SS, F z w = ℓ.imp z * (c0 ℓ s : ℝ) := by
      intro z hz
      have hz' := (mem_filter.1 hz).2.1
      have : ∀ w ∈ SS, F z w = ℓ.imp z := by
        intro w hw
        have hw' := (mem_filter.1 hw).2
        have hl : ℓ.label z ≠ ℓ.label w := fun h => by simp [h, hw'] at hz'
        simp [hF, hl, hℓ.imp_eq_one w hw']
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    rw [Finset.sum_congr rfl h, Finset.sum_mul]
  -- The pairs of two artificial taxa: `G₁² - G₂`.
  have hAA := lbl_sum_label_ne ℓ A
  have himage : A.image ℓ.label = artIn ℓ s \ E := by
    ext D
    simp only [hA, artIn, mem_image, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨m, ⟨hm, h1, h2⟩, rfl⟩
      exact ⟨⟨m, ⟨hm, h1⟩, rfl⟩, h2⟩
    · rintro ⟨⟨m, ⟨hm, h1⟩, rfl⟩, h2⟩
      exact ⟨m, ⟨hm, h1, h2⟩, rfl⟩
  have hfiber : ∀ D ∈ artIn ℓ s \ E, ∑ m ∈ A with ℓ.label m = D, ℓ.imp m = cnt ℓ D s := by
    intro D hD
    obtain ⟨hD1, hD2⟩ := mem_sdiff.1 hD
    obtain ⟨m0, hm0, rfl⟩ := mem_image.1 hD1
    have hart := (mem_filter.1 hm0).2
    rw [cnt, hA, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨by rw [h]; exact hart, by rw [h]; exact hD2⟩, h⟩
  have hG1 : ∑ m ∈ A, ℓ.imp m = ∑ D ∈ artIn ℓ s \ E, cnt ℓ D s := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ℓ.label) (t := A.image ℓ.label)
      (fun z hz => mem_image_of_mem _ hz), himage]
    exact Finset.sum_congr rfl hfiber
  have hG2 : ∑ D ∈ A.image ℓ.label, (∑ m ∈ A with ℓ.label m = D, ℓ.imp m) ^ 2 =
      ∑ D ∈ artIn ℓ s \ E, cnt ℓ D s ^ 2 := by
    rw [himage]
    exact Finset.sum_congr rfl fun D hD => by rw [hfiber D hD]
  rw [pairWeight, hsplit, Finset.sum_union hdisj]
  simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
  rw [hSS2, hSA, hAS, hAA, hG1, hG2, Nat.cast_choose_two ℝ]
  ring

/-- **Lemma 1** (`supp:lem1`; main text, Eq. 14). The total weight of the pairs of species of `s`
with distinct labels is the modified binomial coefficient: `∑_{z, w ∈ L(u) : Z ≠ W} I(z) I(w) =
g₀[u]`. The three terms of Eq. 11 are the pairs of two singletons, of a singleton and an
artificial taxon, and of two artificial taxa. -/
theorem lemma1 {ℓ : Labelling S L} (hℓ : ℓ.IsValid) (s : Finset S) :
    pairWeight ℓ ∅ s = g0 ℓ s := by
  rw [lbl_pairWeight_eq hℓ (by simp) s, sdiff_empty, g0, G1, G2]

/-- `supp:eq:4`: the pairs with labels other than the artificial taxon `Y` have total weight `g_Y`
(Supplement, Eq. 4, as the proof of Lemma 4 uses it: "`Y` must be excluded when `Z` and `W` are
selected, and thus `g_Y[u]` is used instead of `g₀[u]`"). -/
theorem pairWeight_singleton_eq_gY {ℓ : Labelling S L} (hℓ : ℓ.IsValid) {Y : L}
    (hY : ℓ.isArt Y = true) (s : Finset S) :
    pairWeight ℓ {Y} s = gY ℓ Y s := by
  have h1 := lbl_sum_erase_cnt ℓ (fun x => x) rfl hY (s := s) (A := artIn ℓ s) id
  have h2 := lbl_sum_erase_cnt ℓ (fun x => x ^ 2) (by norm_num) hY (s := s) (A := artIn ℓ s) id
  beta_reduce at h1 h2
  rw [lbl_pairWeight_eq hℓ (by simpa using hY) s, sdiff_singleton_eq_erase, h1, h2, gY, G1, G2]

/-- `supp:gXY`: the pairs with labels other than the artificial taxa `X ≠ Y` have total weight
`g_{X,Y}`
(Supplement, Section 5.3 and the proof of Lemma 4). -/
theorem pairWeight_pair_eq_gXY {ℓ : Labelling S L} (hℓ : ℓ.IsValid) {X Y : L}
    (hX : ℓ.isArt X = true) (hY : ℓ.isArt Y = true) (hXY : X ≠ Y) (s : Finset S) :
    pairWeight ℓ {X, Y} s = gXY ℓ X Y s := by
  have hE : ∀ D ∈ ({X, Y} : Finset L), ℓ.isArt D = true := by
    intro D hD
    rcases mem_insert.1 hD with rfl | hD
    · exact hX
    · rw [mem_singleton.1 hD]; exact hY
  have hmem : X ∈ artIn ℓ s → X ∈ (artIn ℓ s).erase Y := fun h => mem_erase.2 ⟨hXY, h⟩
  have h1 := lbl_sum_erase_cnt ℓ (fun x => x) rfl hX hmem
  have h2 := lbl_sum_erase_cnt ℓ (fun x => x ^ 2) (by norm_num) hX hmem
  have h3 := lbl_sum_erase_cnt ℓ (fun x => x) rfl hY (s := s) (A := artIn ℓ s) id
  have h4 := lbl_sum_erase_cnt ℓ (fun x => x ^ 2) (by norm_num) hY (s := s) (A := artIn ℓ s) id
  beta_reduce at h1 h2 h3 h4
  rw [lbl_pairWeight_eq hℓ hE s, sdiff_insert, sdiff_singleton_eq_erase, h1, h2, h3, h4, gXY, G1,
    G2]

set_option linter.unusedSectionVars false in
/-- Excluding a label that labels no species of `s` changes nothing. -/
theorem pairWeight_insert_of_not_mem {E : Finset L} {D : L} {s : Finset S}
    (hD : ∀ m ∈ s, ℓ.label m ≠ D) : pairWeight ℓ (insert D E) s = pairWeight ℓ E s := by
  unfold pairWeight
  congr 1
  refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => ?_
  simp [mem_insert, hD z hz, hD w hw]

/-! ### The counts above a vertex -/

set_option linter.unusedSectionVars false in
/-- `main:above`: the singletons above a vertex are those of the whole tree but the ones below it:
"the number of singletons above `v` is `a - c₀[v]`". -/
theorem c0_sdiff {s s' : Finset S} (h : s' ⊆ s) : c0 ℓ (s \ s') = c0 ℓ s - c0 ℓ s' := by
  unfold c0
  rw [← Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ h)]
  congr 1
  ext m
  simp only [mem_filter, mem_sdiff]
  tauto

/-- `main:above`: "the number of leaves above `v` labeled by each artificial taxon `D` is
`|D| - c_D[v]`", here with the importance values. -/
theorem cnt_sdiff (D : L) {s s' : Finset S} (h : s' ⊆ s) :
    cnt ℓ D (s \ s') = cnt ℓ D s - cnt ℓ D s' := by
  unfold cnt
  simp only [Finset.sum_filter]
  exact Finset.sum_sdiff_eq_sub h

end TreeQmc
