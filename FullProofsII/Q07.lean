import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
  2026 新高考 II 卷 第 7 题
  原题：已知 α 为第二象限角，3 sin 2α cos α = 8 sin α cos 2α，
        则 (1 + sin α) / (2 - cos α) = ?
  A. 3/4  B. 3/5  C. 1/2  D. 5/12
  原卷答案：C
-/
example (x : ℝ)
    (hquad : 0 < Real.sin x ∧ Real.cos x < 0)
    (hEq : 3 * Real.sin (2 * x) * Real.cos x = 8 * Real.sin x * Real.cos (2 * x)) :
    (1 + Real.sin x) / (2 - Real.cos x) = (1 / 2 : ℝ) := by
  have hs_pos : 0 < Real.sin x := hquad.1
  have hc_neg : Real.cos x < 0 := hquad.2
  rw [Real.sin_two_mul, Real.cos_two_mul] at hEq
  have hsimp : 6 * Real.cos x ^ 2 = 8 * (2 * Real.cos x ^ 2 - 1) := by
    nlinarith [hEq, Real.sin_sq_add_cos_sq x]
  have hc2 : Real.cos x ^ 2 = 4 / 5 := by nlinarith
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hc : Real.cos x = -2 * Real.sqrt 5 / 5 := by
    have hsq : (Real.cos x) ^ 2 = (-2 * Real.sqrt 5 / 5) ^ 2 := by nlinarith
    have hcand := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hcand with h | h
    · exact h
    · nlinarith
  have hs_sq : Real.sin x ^ 2 = 1 / 5 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hs : Real.sin x = Real.sqrt 5 / 5 := by
    have hsq : (Real.sin x) ^ 2 = (Real.sqrt 5 / 5) ^ 2 := by nlinarith
    have hcand := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hcand with h | h
    · exact h
    · nlinarith
  rw [hc, hs]
  have h5s : (5 : ℝ) + Real.sqrt 5 ≠ 0 := by positivity
  calc
    (1 + Real.sqrt 5 / 5) / (2 - (-2 * Real.sqrt 5 / 5))
        = ((5 + Real.sqrt 5) / 5) / (2 * (5 + Real.sqrt 5) / 5) := by ring
    _ = (1 : ℝ) / 2 := by field_simp [h5s]
