import Mathlib

/-!
# Exercises — Accumulation Points
# Replace each `sorry` with a real proof!

Hints are given. Use `exact?`, `apply?`, or `#check` to search Mathlib.
-/

open Metric Set Filter

namespace Exercises.AccumulationPoints

/-!
## Exercise 1 ★
Prove that 0 is an accumulation point of the sequence 1/n.

Hint: `AccPt a (𝓟 X)` unfolds to: every nhd of `a` meets `X \ {a}`.
You can use `Metric.accPt_iff` or `tendsto_const_nhds`.
-/
theorem zero_is_accPt_of_inv_nat :
    AccPt (0 : ℝ) (𝓟 (Set.range (fun n : ℕ => (1 : ℝ) / (n + 1)))) := by
  sorry

/-!
## Exercise 2 ★★
An isolated point is NOT an accumulation point.
Prove: if x ∈ X and there exists r > 0 with ball x r ∩ X = {x},
then x is not an accumulation point of X.
-/
theorem isolated_not_accPt {X : Set ℝ} {x : ℝ}
    (hx : x ∈ X)
    (hr : ∃ r > 0, ball x r ∩ X = {x}) :
    ¬ AccPt x (𝓟 X) := by
  sorry

/-!
## Exercise 3 ★★
The closure of X equals X union its accumulation points.
Prove one direction: if x is an accumulation point of X, then x ∈ closure X.

Hint: `mem_closure_iff_nhds` or `AccPt.nhds_inter`
-/
theorem accPt_mem_closure {X : Set ℝ} {x : ℝ}
    (h : AccPt x (𝓟 X)) : x ∈ closure X := by
  sorry

/-!
## Exercise 4 ★★★
Every bounded infinite subset of ℝⁿ has an accumulation point.
(Bolzano–Weierstrass)

This one is hard — try to find it in Mathlib with `exact?` or search for
`IsSeqCompact`, `tendsto_subseq`.
-/
theorem bolzano_weierstrass {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hb : Bornology.IsBounded s) (hinf : s.Infinite) :
    ∃ a, AccPt a (𝓟 s) := by
  sorry

end Exercises.AccumulationPoints
