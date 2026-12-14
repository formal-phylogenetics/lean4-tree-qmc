module

public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.Detach

/-!
# The divide-and-conquer framework

Han, Molloy 2023, Results, "Overview of TREE-QMC method", and Supplemental Materials, Section 1
("Subproblems and Artificial Taxa", Fig. S1), the framework of wQMC (Snir, Rao 2010; Avni et al.
2014) that TREE-QMC builds on. Unrooted trees are given by the sides of their splits
(`Phylogenetics.IsUnrootedTree`).

* `Satisfied`, `Violated`, `Untouched`, `Deferred`: the four cases of a quartet `A, B | C, D`
  relative to a bipartition `E | F` of the labels; `supp_quartet_cases`: each quartet on four
  labels is in exactly one.
* `supp_discard`: a satisfied quartet is displayed, and a violated one is not, by every tree that
  displays `E | F`: "it will be satisfied or violated regardless of the bipartitions produced at
  future steps in the divide phase".
* `main_recursion_base`: "The recursion terminates when the subproblem has three or fewer taxa, as
  there is only one possible tree that can be returned."
* `conquer`, `main_conquer`: "At each step in the conquer phase, trees for complementary
  subproblems are connected at the related artificial taxa": the subproblem on `E` has the species
  of `E` and an artificial taxon (`none`) standing for the others, and the two trees joined there
  give a tree on all the species that displays `E | F`, binary if both are.
-/

@[expose] public section

namespace TreeQmc

open Finset Phylogenetics

section Cases

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The quartet `A, B | C, D` is *satisfied* by the bipartition `E | F` (`F = Eᶜ`): `A, B ∈ E` and
`C, D ∈ F`, or the reverse. -/
def Satisfied (E : Finset L) (A B C D : L) : Prop :=
  (A ∈ E ∧ B ∈ E ∧ C ∈ Eᶜ ∧ D ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ B ∈ Eᶜ ∧ C ∈ E ∧ D ∈ E)

/-- The quartet `A, B | C, D` is *violated* by `E | F`: `A, C ∈ E` and `B, D ∈ F`, or `A, D ∈ E`
and `B, C ∈ F`, or the reverse of either. -/
def Violated (E : Finset L) (A B C D : L) : Prop :=
  (A ∈ E ∧ C ∈ E ∧ B ∈ Eᶜ ∧ D ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ C ∈ Eᶜ ∧ B ∈ E ∧ D ∈ E) ∨
    (A ∈ E ∧ D ∈ E ∧ B ∈ Eᶜ ∧ C ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ D ∈ Eᶜ ∧ B ∈ E ∧ C ∈ E)

/-- The quartet `A, B | C, D` is *untouched* by `E | F`: `|{A, B, C, D} ∩ E| = 4` or
`|{A, B, C, D} ∩ F| = 4`. -/
def Untouched (E : Finset L) (A B C D : L) : Prop :=
  (({A, B, C, D} : Finset L) ∩ E).card = 4 ∨ (({A, B, C, D} : Finset L) ∩ Eᶜ).card = 4

/-- The quartet `A, B | C, D` is *deferred* by `E | F`: `|{A, B, C, D} ∩ E| = 3` or
`|{A, B, C, D} ∩ F| = 3`. -/
def Deferred (E : Finset L) (A B C D : L) : Prop :=
  (({A, B, C, D} : Finset L) ∩ E).card = 3 ∨ (({A, B, C, D} : Finset L) ∩ Eᶜ).card = 3

/-- `supp:quartet-cases`: a quartet on four labels is in exactly one of the four cases. -/
theorem supp_quartet_cases (E : Finset L) {A B C D : L}
    (h4 : ({A, B, C, D} : Finset L).card = 4) :
    (Satisfied E A B C D ∨ Violated E A B C D ∨ Untouched E A B C D ∨ Deferred E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Violated E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Untouched E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Deferred E A B C D) ∧
      ¬ (Violated E A B C D ∧ Untouched E A B C D) ∧
      ¬ (Violated E A B C D ∧ Deferred E A B C D) ∧
      ¬ (Untouched E A B C D ∧ Deferred E A B C D) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h4
  have hcount : ∀ F : Finset L, (({A, B, C, D} : Finset L) ∩ F).card =
      (if A ∈ F then 1 else 0) + (if B ∈ F then 1 else 0) + (if C ∈ F then 1 else 0) +
        (if D ∈ F then 1 else 0) := by
    intro F
    rw [← filter_mem_eq_inter, card_filter, sum_insert (by simp [hab, hac, had]),
      sum_insert (by simp [hbc, hbd]), sum_insert (by simp [hcd]), sum_singleton]
    ring
  unfold Satisfied Violated Untouched Deferred
  rw [hcount, hcount]
  simp only [mem_compl]
  by_cases hA : A ∈ E <;> by_cases hB : B ∈ E <;> by_cases hC : C ∈ E <;> by_cases hD : D ∈ E <;>
    simp [hA, hB, hC, hD]

omit [Fintype L] in
/-- A side `X` traces the cherry `{a, b}` on four distinct labels `a, b, c, d` exactly when it
contains `a` and `b` but neither `c` nor `d`. -/
private theorem inter_eq_pair_iff {X : Finset L} {a b c d : L}
    (h4 : ({a, b, c, d} : Finset L).card = 4) :
    X ∩ {a, b, c, d} = {a, b} ↔ a ∈ X ∧ b ∈ X ∧ c ∉ X ∧ d ∉ X := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h4
  constructor
  · intro h
    have hm : ∀ x, x ∈ X ∩ {a, b, c, d} ↔ x ∈ ({a, b} : Finset L) := fun x => by rw [h]
    simp only [mem_inter, mem_insert, mem_singleton] at hm
    refine ⟨((hm a).2 (Or.inl rfl)).1, ((hm b).2 (Or.inr rfl)).1, fun hc => ?_, fun hd => ?_⟩
    · rcases (hm c).1 ⟨hc, by simp⟩ with h' | h' <;> simp_all
    · rcases (hm d).1 ⟨hd, by simp⟩ with h' | h' <;> simp_all
  · rintro ⟨ha, hb, hc, hd⟩
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx hc
      · exact absurd hx hd
    · rintro (rfl | rfl)
      · simp [ha]
      · simp [hb]

omit [Fintype L] in
/-- A side `X` traces the cherry `{c, d}` on four distinct labels `a, b, c, d` exactly when it
contains `c` and `d` but neither `a` nor `b`. -/
private theorem inter_eq_pair_iff' {X : Finset L} {a b c d : L}
    (h4 : ({a, b, c, d} : Finset L).card = 4) :
    X ∩ {a, b, c, d} = {c, d} ↔ c ∈ X ∧ d ∈ X ∧ a ∉ X ∧ b ∉ X := by
  have he : ({a, b, c, d} : Finset L) = {c, d, a, b} := by ext x; simp; tauto
  rw [he] at h4 ⊢
  exact inter_eq_pair_iff h4

/-- `supp:discard`: "If the quartet is satisfied or violated, it is discarded because it will be
satisfied or violated regardless of the bipartitions produced at future steps": every tree that
displays the bipartition `E | F` displays the satisfied quartets and none of the violated ones. -/
theorem supp_discard {T : Finset (Finset L)} (hT : IsUnrootedTree T) {E : Finset L} (hE : E ∈ T)
    {A B C D : L} (h4 : ({A, B, C, D} : Finset L).card = 4) :
    (Satisfied E A B C D → Displays T (quartetTree A B C D h4)) ∧
      (Violated E A B C D → ¬ Displays T (quartetTree A B C D h4)) := by
  unfold Satisfied Violated
  simp only [mem_compl]
  refine ⟨fun hs => ⟨E, hE, ?_⟩, fun hv ⟨X, hX, hXs⟩ => ?_⟩
  · rw [quartetTree_val, quartetTree_taxa, mem_insert, mem_singleton, inter_eq_pair_iff h4,
      inter_eq_pair_iff' h4]
    tauto
  · rw [quartetTree_val, quartetTree_taxa, mem_insert, mem_singleton, inter_eq_pair_iff h4,
      inter_eq_pair_iff' h4] at hXs
    -- The side `X` traces `A, B | C, D` and the side `E` traces `A, C | B, D` or `A, D | B, C`:
    -- the two sides are incompatible.
    have hc : (∀ x, x ∈ X → x ∈ E) ∨ (∀ x, x ∈ E → x ∈ X) ∨ (∀ x, x ∈ X → x ∉ E) ∨
        (∀ x, x ∈ X ∨ x ∈ E) := by
      rcases hT.compatible hX hE with h | h | h | h
      · exact Or.inl fun x hx => h hx
      · exact Or.inr (Or.inl fun x hx => h hx)
      · exact Or.inr (Or.inr (Or.inl fun x hx => disjoint_left.1 h hx))
      · exact Or.inr (Or.inr (Or.inr fun x => mem_union.1 (h ▸ mem_univ x)))
    rcases hc with h | h | h | h <;>
      have hA := h A <;> have hB := h B <;> have hC := h C <;> have hD := h D <;> tauto

/-- `main:recursion-base`: on three or fewer taxa there is only one unrooted tree. -/
theorem main_recursion_base (hL : Fintype.card L ≤ 3) {T T' : Finset (Finset L)}
    (hT : IsUnrootedTree T) (hT' : IsUnrootedTree T') : T = T' := by
  -- On at most three labels, every nonempty proper subset is a singleton or the complement of
  -- one, so a tree has all of them as sides.
  have key : ∀ {T : Finset (Finset L)}, IsUnrootedTree T → ∀ A : Finset L,
      A ∈ T ↔ A.Nonempty ∧ Aᶜ.Nonempty := by
    intro T hT A
    refine ⟨fun hA => ⟨hT.nonempty_of_mem hA, hT.nonempty_of_mem (hT.compl_mem hA)⟩, ?_⟩
    rintro ⟨h1, h2⟩
    have c1 := card_pos.2 h1
    have c2 := card_pos.2 h2
    have hc := card_compl A
    have hSF := hT.isSplitFamily (by omega)
    by_cases hA : A.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hA
      exact hSF.singleton_mem x
    · obtain ⟨x, hx⟩ := card_eq_one.1 (show Aᶜ.card = 1 by omega)
      have := hSF.compl_mem _ (hSF.singleton_mem x)
      rwa [← hx, compl_compl] at this
  ext A
  rw [key hT, key hT']

end Cases

section Conquer

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A side of a split of the tree of the subproblem on `E`, whose taxa are the species of `E` and an
artificial taxon (`none`) standing for the other species, lifted to the species: a species of `E`
is on the side when its leaf is, and a species outside `E` when the artificial taxon is. -/
def liftSide (E : Finset S) (A : Finset (Option E)) : Finset S :=
  univ.filter fun x => if hx : x ∈ E then some ⟨x, hx⟩ ∈ A else none ∈ A

/-- The taxon of the subproblem on `F` that stands for the species `x`: its leaf when `x ∈ F`, the
artificial taxon otherwise. -/
private def proj (F : Finset S) (x : S) : Option F :=
  if hx : x ∈ F then some ⟨x, hx⟩ else none

/-- A species is on a lifted side exactly when the taxon standing for it is on the side. -/
private theorem mem_liftSide {F : Finset S} {A : Finset (Option F)} {x : S} :
    x ∈ liftSide F A ↔ proj F x ∈ A := by
  unfold liftSide proj
  by_cases hx : x ∈ F <;> simp [hx]

omit [Fintype S] in
private theorem proj_of_mem {F : Finset S} {x : S} (hx : x ∈ F) : proj F x = some ⟨x, hx⟩ := by
  simp [proj, hx]

omit [Fintype S] in
private theorem proj_of_not_mem {F : Finset S} {x : S} (hx : x ∉ F) : proj F x = none := by
  simp [proj, hx]

omit [Fintype S] in
private theorem proj_eq_some {F : Finset S} {x : S} {z : F} : proj F x = some z ↔ x = z.1 := by
  by_cases hx : x ∈ F
  · rw [proj_of_mem hx, Option.some_inj, Subtype.ext_iff]
  · rw [proj_of_not_mem hx]
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact hx z.2

omit [Fintype S] in
private theorem proj_eq_none {F : Finset S} {x : S} : proj F x = none ↔ x ∉ F := by
  by_cases hx : x ∈ F
  · simp [proj_of_mem hx, hx]
  · simp [proj_of_not_mem hx, hx]

/-- Lifting commutes with complements. -/
private theorem liftSide_compl (F : Finset S) (A : Finset (Option F)) :
    liftSide F Aᶜ = (liftSide F A)ᶜ := by
  ext x
  simp [mem_liftSide]

/-- The leaf of a species lifts to the species. -/
private theorem liftSide_singleton (F : Finset S) (z : F) : liftSide F {some z} = {z.1} := by
  ext x
  simp [mem_liftSide, proj_eq_some]

/-- The side of the pendant edge of the artificial taxon away from it lifts to the species of the
subproblem. -/
private theorem liftSide_compl_none (F : Finset S) : liftSide F {none}ᶜ = F := by
  ext x
  simp [mem_liftSide, proj_eq_none]

/-- A nonempty side lifts to a nonempty side when the artificial taxon stands for some species. -/
private theorem liftSide_nonempty {F : Finset S} (hF : Fᶜ.Nonempty) {A : Finset (Option F)}
    (hA : A.Nonempty) : (liftSide F A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  cases a with
  | none =>
    obtain ⟨y, hy⟩ := hF
    exact ⟨y, mem_liftSide.2 (by rwa [proj_of_not_mem (mem_compl.1 hy)])⟩
  | some z =>
    exact ⟨z.1, mem_liftSide.2 (by rwa [proj_of_mem z.2])⟩

/-- Lifting the sides of one tree keeps them compatible. -/
private theorem liftSide_compatible {F : Finset S} {A B : Finset (Option F)}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    liftSide F A ⊆ liftSide F B ∨ liftSide F B ⊆ liftSide F A ∨
      Disjoint (liftSide F A) (liftSide F B) ∨ liftSide F A ∪ liftSide F B = univ := by
  rcases h with h | h | h | h
  · exact Or.inl fun x hx => mem_liftSide.2 (h (mem_liftSide.1 hx))
  · exact Or.inr (Or.inl fun x hx => mem_liftSide.2 (h (mem_liftSide.1 hx)))
  · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hA hB =>
      disjoint_left.1 h (mem_liftSide.1 hA) (mem_liftSide.1 hB))))
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
    have : proj F x ∈ A ∪ B := h ▸ mem_univ _
    rcases mem_union.1 this with h' | h'
    · exact mem_union_left _ (mem_liftSide.2 h')
    · exact mem_union_right _ (mem_liftSide.2 h')

/-- A side of the tree on `E` and a side of the tree on `Eᶜ` lift to compatible sides: a side
without the artificial taxon lifts into its subproblem, and a side with it lifts to a superset of
the other subproblem. -/
private theorem liftSide_compatible_mixed {E : Finset S} (A : Finset (Option E))
    (B : Finset (Option (Eᶜ : Finset S))) :
    liftSide E A ⊆ liftSide Eᶜ B ∨ liftSide Eᶜ B ⊆ liftSide E A ∨
      Disjoint (liftSide E A) (liftSide Eᶜ B) ∨ liftSide E A ∪ liftSide Eᶜ B = univ := by
  have h1 : ∀ x, x ∈ E → proj Eᶜ x = none := fun x hx => proj_of_not_mem (by simpa using hx)
  have h2 : ∀ x, x ∉ E → proj E x = none := fun x hx => proj_of_not_mem hx
  by_cases hA : none ∈ A <;> by_cases hB : none ∈ B
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
    by_cases hx : x ∈ E
    · exact mem_union_right _ (mem_liftSide.2 (by rw [h1 x hx]; exact hB))
    · exact mem_union_left _ (mem_liftSide.2 (by rw [h2 x hx]; exact hA))
  · refine Or.inr (Or.inl fun x hx => ?_)
    have hxE : x ∉ E := by
      intro hxE
      have := mem_liftSide.1 hx
      rw [h1 x hxE] at this
      exact hB this
    exact mem_liftSide.2 (by rw [h2 x hxE]; exact hA)
  · refine Or.inl fun x hx => ?_
    have hxE : x ∈ E := by
      by_contra hxE
      have := mem_liftSide.1 hx
      rw [h2 x hxE] at this
      exact hA this
    exact mem_liftSide.2 (by rw [h1 x hxE]; exact hB)
  · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hxA hxB => ?_)))
    by_cases hx : x ∈ E
    · have := mem_liftSide.1 hxB
      rw [h1 x hx] at this
      exact hB this
    · have := mem_liftSide.1 hxA
      rw [h2 x hx] at this
      exact hA this

omit [Fintype S] in
/-- The tree of a subproblem on a nonempty set of species, with its artificial taxon, has at least
two taxa. -/
private theorem isSplitFamily_of_nonempty {F : Finset S} (hF : F.Nonempty)
    {T : Finset (Finset (Option F))} (hT : IsUnrootedTree T) : IsSplitFamily T :=
  hT.isSplitFamily (by
    rw [Fintype.card_option, Fintype.card_coe]
    have := card_pos.2 hF
    omega)

/-- A binary tree of the subproblem on `F` resolves, once lifted, every four species with at most
one outside `F`: the taxa standing for them are distinct, and the side resolving these taxa lifts to
a side resolving the species. -/
private theorem displays_liftSide {F : Finset S} {T : Finset (Finset (Option F))}
    (hT : IsBinaryTree T) {q : Finset S} (hq : q.card = 4) (h1 : (q \ F).card ≤ 1) :
    ∃ s ∈ treesOn q, Displays (T.image (liftSide F)) s := by
  have hinj : Set.InjOn (proj F) q := by
    intro x hx y hy hxy
    by_cases hxF : x ∈ F
    · rw [proj_of_mem hxF] at hxy
      exact (proj_eq_some.1 hxy.symm).symm
    · by_cases hyF : y ∈ F
      · rw [proj_of_mem hyF] at hxy
        exact proj_eq_some.1 hxy
      · exact card_le_one.1 h1 x (mem_sdiff.2 ⟨hx, hxF⟩) y (mem_sdiff.2 ⟨hy, hyF⟩)
  have hq' : (q.image (proj F)).card = 4 := by rw [card_image_of_injOn hinj, hq]
  obtain ⟨s, hs, A, hA, hAs⟩ := hT.exists_displays hq'
  rw [mem_treesOn.1 hs] at hAs
  have h2 : (A ∩ q.image (proj F)).card = 2 := s.card_of_mem hAs
  have himage : (liftSide F A ∩ q).image (proj F) = A ∩ q.image (proj F) := by
    ext y
    simp only [mem_image, mem_inter, mem_liftSide]
    constructor
    · rintro ⟨x, ⟨hxA, hxq⟩, rfl⟩
      exact ⟨hxA, x, hxq, rfl⟩
    · rintro ⟨hyA, x, hxq, rfl⟩
      exact ⟨x, ⟨hyA, hxq⟩, rfl⟩
  have h2' : (liftSide F A ∩ q).card = 2 := by
    rw [← h2, ← himage, card_image_of_injOn (hinj.mono (coe_subset.2 inter_subset_right))]
  exact ⟨_, mem_treesOn.2 (quartetOfCherry_taxa _ _ hq inter_subset_right h2'),
    displays_quartetOfCherry (mem_image_of_mem _ hA) hq h2'⟩

/-- The conquer step: the trees `T₁` of the subproblem on `E` and `T₂` of the subproblem on `Eᶜ`,
connected at their artificial taxa. -/
def conquer (E : Finset S) (T₁ : Finset (Finset (Option E)))
    (T₂ : Finset (Finset (Option (Eᶜ : Finset S)))) : Finset (Finset S) :=
  T₁.image (liftSide E) ∪ T₂.image (liftSide Eᶜ)

/-- `main:conquer`: connecting the trees of two complementary subproblems at their artificial taxa
gives a tree on all the species, which displays the bipartition `E | F`, and is binary when both
are. -/
theorem main_conquer {E : Finset S} (hE : E.Nonempty) (hF : Eᶜ.Nonempty)
    {T₁ : Finset (Finset (Option E))} {T₂ : Finset (Finset (Option (Eᶜ : Finset S)))}
    (h₁ : IsUnrootedTree T₁) (h₂ : IsUnrootedTree T₂) :
    IsUnrootedTree (conquer E T₁ T₂) ∧ E ∈ conquer E T₁ T₂ ∧
      (IsBinaryTree T₁ → IsBinaryTree T₂ → IsBinaryTree (conquer E T₁ T₂)) := by
  have hS₁ := isSplitFamily_of_nonempty hE h₁
  have hS₂ := isSplitFamily_of_nonempty hF h₂
  have hFc : (Eᶜ)ᶜ.Nonempty := by rwa [compl_compl]
  -- The pendant edge of the artificial taxon of `T₁` lifts to `E | Eᶜ`.
  have hEmem : E ∈ conquer E T₁ T₂ :=
    mem_union_left _ (mem_image.2
      ⟨{none}ᶜ, hS₁.compl_mem _ (hS₁.singleton_mem none), liftSide_compl_none E⟩)
  have hX : 2 ≤ Fintype.card S := by
    have := card_pos.2 hE
    have := card_pos.2 hF
    have := card_compl E
    have := card_le_univ E
    omega
  have hU : IsUnrootedTree (conquer E T₁ T₂) := by
    refine (isUnrootedTree_iff hX _).2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      · exact liftSide_nonempty hF (hS₁.nonempty B hB)
      · exact liftSide_nonempty hFc (hS₂.nonempty B hB)
    · intro A hA
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      · rw [← liftSide_compl]
        exact liftSide_nonempty hF (hS₁.compl_nonempty B hB)
      · rw [← liftSide_compl]
        exact liftSide_nonempty hFc (hS₂.compl_nonempty B hB)
    · intro A hA
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      · rw [← liftSide_compl]
        exact mem_union_left _ (mem_image_of_mem _ (hS₁.compl_mem B hB))
      · rw [← liftSide_compl]
        exact mem_union_right _ (mem_image_of_mem _ (hS₂.compl_mem B hB))
    · intro x
      by_cases hx : x ∈ E
      · exact mem_union_left _ (mem_image.2
          ⟨{some ⟨x, hx⟩}, hS₁.singleton_mem _, liftSide_singleton E ⟨x, hx⟩⟩)
      · exact mem_union_right _ (mem_image.2 ⟨{some ⟨x, mem_compl.2 hx⟩}, hS₂.singleton_mem _,
          liftSide_singleton Eᶜ ⟨x, mem_compl.2 hx⟩⟩)
    · intro A hA B hB
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨A', hA', rfl⟩ := mem_image.1 hA <;>
        rcases mem_union.1 hB with hB | hB <;> obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      · exact liftSide_compatible (hS₁.compatible A' hA' B' hB')
      · exact liftSide_compatible_mixed A' B'
      · exact compatible_symm (liftSide_compatible_mixed B' A')
      · exact liftSide_compatible (hS₂.compatible A' hA' B' hB')
  refine ⟨hU, hEmem, fun hb₁ hb₂ => isBinaryTree_of_forall_displays hU fun q hq => ?_⟩
  -- Four species with at most one outside `E` are resolved by `T₁`, with at most one in `E` by
  -- `T₂`, and two in `E` and two outside by `E | Eᶜ`.
  by_cases hq₁ : (q \ E).card ≤ 1
  · obtain ⟨s, hs, hd⟩ := displays_liftSide hb₁ hq hq₁
    exact ⟨s, hs, hd.mono subset_union_left⟩
  by_cases hq₂ : (q \ Eᶜ).card ≤ 1
  · obtain ⟨s, hs, hd⟩ := displays_liftSide hb₂ hq hq₂
    exact ⟨s, hs, hd.mono subset_union_right⟩
  have h2 : (E ∩ q).card = 2 := by
    have he : q \ Eᶜ = q ∩ E := by
      ext x
      simp
    rw [he] at hq₂
    have := card_sdiff_add_card_inter q E
    rw [inter_comm]
    omega
  exact ⟨_, mem_treesOn.2 (quartetOfCherry_taxa _ _ hq inter_subset_right h2),
    displays_quartetOfCherry hEmem hq h2⟩

end Conquer

end TreeQmc
