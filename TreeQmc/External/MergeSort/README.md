# Merge sort

**Source.** Sorting in `O(s log s)` comparisons, which the proof of Lemma 3 of the Supplemental
Materials takes for granted: "This is achieved by sorting the elements of `θ`, which if can done with
a reasonable method takes `O(s log s)` time." The reasonable method is merge sort, a textbook
algorithm.

**Statement.** [`External.MergeSort.sort_spec`](Comparisons.lean#L25): on a list of `s` reals, merge sort returns a sorted
permutation of the list after at most `s ⌈log₂ s⌉` comparisons.

**Use.** The cost model of Algorithm 4 ([`TreeQmc.alg4Cost`](../../../palomar/TreeQmc/Challenge.lean#L223)) charges the sorting of line 6
`TreeQmc.mergeSortBound s = s ⌈log₂ s⌉` operations; [`TreeQmc.sort_cost_le_mergeSortBound`](../../Complexity/MaxCut.lean#L195) ties
this charge to merge sort, and [`TreeQmc.lemma3`](../../Complexity/MaxCut.lean#L206) bounds the total.

**Proof.** From CSLib (`Cslib.Algorithms.Lean.TimeM.mergeSort`, with `mergeSort_correct` and
`mergeSort_time`), which counts comparisons in its time monad `TimeM`.
