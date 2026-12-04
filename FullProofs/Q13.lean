import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-
  2026 北京卷 第13题（原卷完整结论，端到端）
  题设：音高 y = lg(1 + f/700)，且 lg 2 ≤ y < 3 lg 2。
  用 Real.logb 10 直接形式化常用对数 lg，不换成自然对数。
  结论：700 ≤ f < 4900。
-/
example (f y : ℝ) (hpos : 0 < 1 + f / 700)
    (hy : y = Real.logb 10 (1 + f / 700))
    (h1 : Real.logb 10 2 ≤ y)
    (h2 : y < 3 * Real.logb 10 2) :
    700 ≤ f ∧ f < 4900 := by
  subst y
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hp2 : 0 < (2 : ℝ) := by norm_num
  have h8 : Real.logb 10 8 = 3 * Real.logb 10 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow]
    norm_num
  rw [← h8] at h2
  have ha : (2 : ℝ) ≤ 1 + f / 700 := (Real.logb_le_logb h10 hp2 hpos).mp h1
  have hb : 1 + f / 700 < (8 : ℝ) := (Real.logb_lt_logb_iff h10 hpos (by norm_num)).mp h2
  constructor <;> linarith
