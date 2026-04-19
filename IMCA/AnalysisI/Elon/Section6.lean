import Mathlib

/-!
# Elon Lag    es Lima — Análise Real, §6
# Pontos de acumulação / Accumulation Points

Reference: Lima, Elon Lages. "Análise Real Vol. 1", §6
-/

open Metric Set Filter

namespace Elon.Section6

variable {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)}

/-!
## 6.1 — Equivalent characterizations of accumulation points

`a` is an accumulation point of `X` iff every open ball around `a`
contains a point of `X` different from `a`.

In Mathlib: `AccPt a (𝓟 X)`  ↔  `a ∈ closure (X \ {a})`
-/

/-- (i) → accumulation point: via sequence xₖ ∈ X, xₖ ≠ a, xₖ → a -/
theorem accPt_of_seq
    (h : ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, x k ∈ X) ∧ (∀ k, x k ≠ a) ∧ Filter.Tendsto x atTop (nhds a)) :
    AccPt a (𝓟 X) := by
  sorry

/-- accumulation point → (i): extract sequence with xₖ ∈ X, xₖ ≠ a, xₖ → a -/
theorem seq_of_accPt (h : AccPt a (𝓟 X)) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, x k ∈ X) ∧ (∀ k, x k ≠ a) ∧ Filter.Tendsto x atTop (nhds a) := by
  sorry

/-- (ii): sequence with pairwise distinct terms also characterizes accumulation -/
theorem accPt_of_injective_seq
    (h : ∃ y : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, y k ∈ X) ∧ Function.Injective y ∧ Filter.Tendsto y atTop (nhds a)) :
    AccPt a (𝓟 X) := by
  sorry

/-!
## 6.2 — Discrete sets have pairwise disjoint open ball covers

If no point of X is an accumulation point of X,
then each x ∈ X has an open ball Bₓ such that Bₓ ∩ Bᵧ = ∅ for x ≠ y in X.
-/
theorem discrete_disjoint_balls
    (hX : ∀ x ∈ X, ¬ AccPt x (𝓟 X)) :
    ∃ r : X → ℝ, (∀ x : X, 0 < r x) ∧
      ∀ x y : X, x ≠ y → ball (x : EuclideanSpace ℝ (Fin n)) (r x) ∩
                           ball (y : EuclideanSpace ℝ (Fin n)) (r y) = ∅ := by
  sorry

/-!
## 6.3 — Every discrete set is countable
-/
theorem discrete_set_countable
    (hX : ∀ x ∈ X, ¬ AccPt x (𝓟 X)) :
    X.Countable := by
  sorry

end Elon.Section6
