import Mathlib

namespace AnalysisI.Continuity

/-!
# Continuity in ℝ²

Problem: f : ℝ² → ℝ defined by
  f(x, y) = xy / (x² + y²)   if (x, y) ≠ (0, 0)
  f(0, 0) = 0

Show that f is NOT continuous at the origin.

Strategy (from class): approach along the diagonal (t, t).
  g(t) = f(t, t) = t² / (2t²) = 1/2  for all t ≠ 0
So g(t) → 1/2 ≠ 0 = f(0, 0). Contradiction.
-/

noncomputable def f : ℝ × ℝ → ℝ := fun p =>
  if p = (0, 0) then 0
  else p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

@[simp]
lemma f_at_origin : f (0, 0) = 0 := by simp [f]

lemma f_away_from_origin (p : ℝ × ℝ) (hp : p ≠ (0, 0)) :
    f p = p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) := by
  simp [f, hp]

-- Along the diagonal: f(t, t) = 1/2 for t ≠ 0
lemma f_on_diagonal {t : ℝ} (ht : t ≠ 0) : f (t, t) = 1 / 2 := by
  have hne : (t, t) ≠ (0, 0) := by simp [ht]
  rw [f_away_from_origin _ hne]
  field_simp
  ring

-- f is NOT continuous at the origin
theorem f_not_continuous_at_origin : ¬ ContinuousAt f (0, 0) := by
  intro h
  -- The sequence aₙ = (1/(n+1), 1/(n+1)) → (0, 0)
  -- but f(aₙ) = 1/2 for all n, so f(aₙ) → 1/2 ≠ 0 = f(0,0)
  have hseq : ∀ n : ℕ, f ((1 : ℝ) / (↑n + 1), (1 : ℝ) / (↑n + 1)) = 1 / 2 := fun n =>
    f_on_diagonal (by positivity)
  -- By continuity, f(aₙ) → f(0,0) = 0
  have htend0 : Filter.Tendsto
      (fun n : ℕ => f ((1 : ℝ) / (↑n + 1), (1 : ℝ) / (↑n + 1)))
      Filter.atTop (nhds 0) := by
    have haₙ : Filter.Tendsto
        (fun n : ℕ => ((1 : ℝ) / (↑n + 1), (1 : ℝ) / (↑n + 1)))
        Filter.atTop (nhds (0, 0)) := by
      rw [nhds_prod_eq]
      constructor <;> simp [tendsto_nhds_zero, tendsto_const_nhds]
      all_goals exact (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds))).tendsto_nhds_zero
    simpa [f_at_origin] using h.tendsto.comp haₙ
  -- But f(aₙ) = 1/2 constantly, so it tends to 1/2
  have htend_half : Filter.Tendsto
      (fun n : ℕ => f ((1 : ℝ) / (↑n + 1), (1 : ℝ) / (↑n + 1)))
      Filter.atTop (nhds (1 / 2)) := by
    simp_rw [hseq]; exact tendsto_const_nhds
  -- Uniqueness of limits: 0 = 1/2, contradiction
  have := tendsto_nhds_unique htend0 htend_half
  norm_num at this

end AnalysisI.Continuity
