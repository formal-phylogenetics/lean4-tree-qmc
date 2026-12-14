module

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Basic.Real.Basic

/-!
# Sorting in `O(s log s)` comparisons: merge sort

Han, Molloy 2023, Supplemental Materials, the proof of Lemma 3: "This is achieved by sorting the
elements of `θ`, which if can done with a reasonable method takes `O(s log s)` time." The method
here is merge sort as CSLib defines it, with its count of comparisons
(`Cslib.Algorithms.Lean.TimeM.mergeSort`): on a list of `s` reals it returns the sorted permutation
of the list (CSLib's `mergeSort_correct`) after at most `s ⌈log₂ s⌉` comparisons (`mergeSort_time`).
-/

@[expose] public section

namespace External.MergeSort

open Cslib.Algorithms.Lean.TimeM

/-- **Merge sort** sorts a list of `s` reals with at most `s ⌈log₂ s⌉` comparisons: its result is
sorted and a permutation of the list (CSLib's `mergeSort_correct`), and its count of comparisons is
at most `s ⌈log₂ s⌉` (CSLib's `mergeSort_time`). -/
theorem sort_spec (xs : List ℝ) :
    List.Pairwise (· ≤ ·) (mergeSort xs).ret ∧ (mergeSort xs).ret.Perm xs ∧
      (mergeSort xs).time ≤ xs.length * Nat.clog 2 xs.length :=
  ⟨(mergeSort_correct xs).1, (mergeSort_correct xs).2, mergeSort_time xs⟩

end External.MergeSort
