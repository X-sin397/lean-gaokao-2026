import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-
  2026 新高考 I 卷 第4题（原卷核对：y = 5x + 8ln x 在 (1,5) 处切线）
  切线斜率 y'(1) = 13，切线方程 y = 13x - 8，答案 D。
-/
private lemma hder13 : HasDerivAt (fun x : ℝ => 5 * x + 8 * Real.log x) 13 1 := by
  have h1 : HasDerivAt (fun x : ℝ => 5 * x) 5 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (5 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 8 * Real.log x) 8 1 := by
    have hlog : HasDerivAt Real.log ((1 : ℝ)⁻¹) (1 : ℝ) :=
      Real.hasDerivAt_log (show (1 : ℝ) ≠ 0 by norm_num)
    simpa using hlog.const_mul (8 : ℝ)
  have h := h1.add h2
  change HasDerivAt (fun x : ℝ => 5 * x + 8 * Real.log x) ((5 : ℝ) + 8) 1 at h
  norm_num at h ⊢
  exact h

example (m c : ℝ)
    (hderm : HasDerivAt (fun x : ℝ => 5 * x + 8 * Real.log x) m 1)
    (hpass : m * 1 + c = 5) : m = 13 ∧ c = -8 := by
  have hm : m = 13 := hderm.unique hder13
  subst m
  constructor
  · rfl
  · norm_num at hpass ⊢
    linarith
