import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-
  2026 新高考 I 卷 第5题（原卷核对：两抛物线过 (4,8)）
  p1 = 8, p2 = 1，焦点 F1(4,0), F2(0,1/2)，距离 √65/2，答案 D。
-/
example (p1 p2 : ℝ) (h1 : (8 : ℝ) ^ 2 = 2 * p1 * 4) (h2 : (4 : ℝ) ^ 2 = 2 * p2 * 8) :
    p1 = 8 ∧ p2 = 1 ∧
      Real.sqrt ((p1 / 2 - 0) ^ 2 + (0 - p2 / 2) ^ 2) = Real.sqrt 65 / 2 := by
  have hp1 : p1 = 8 := by nlinarith
  have hp2 : p2 = 1 := by nlinarith
  subst p1
  subst p2
  refine ⟨rfl, rfl, ?_⟩
  have hs : (Real.sqrt ((8 / 2 - 0 : ℝ) ^ 2 + (0 - 1 / 2 : ℝ) ^ 2)) ^ 2 = (Real.sqrt 65 / 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (8 / 2 - 0 : ℝ) ^ 2 + (0 - 1 / 2 : ℝ) ^ 2)]
    rw [show (Real.sqrt 65 / 2) ^ 2 = (Real.sqrt 65) ^ 2 / 4 by ring]
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (65 : ℝ))]
    norm_num
  have hnon1 : 0 ≤ Real.sqrt ((8 / 2 - 0 : ℝ) ^ 2 + (0 - 1 / 2 : ℝ) ^ 2) := Real.sqrt_nonneg _
  have hnon2 : 0 ≤ Real.sqrt 65 / 2 := by positivity
  nlinarith
