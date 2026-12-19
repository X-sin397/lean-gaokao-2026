import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-
  2026 新高考 I 卷 第12题（原卷核对：双曲线 5x²-6y²=1 的离心率）
  a²=1/5, b²=1/6, c²=a²+b²=11/30，e=c/a=√(11/6)=√66/6。
-/
private lemma hsqrt_eq : Real.sqrt ((11 : ℝ) / 6) = Real.sqrt 66 / 6 := by
  have hs : (Real.sqrt ((11 : ℝ) / 6)) ^ 2 = (Real.sqrt 66 / 6) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (11 : ℝ) / 6)]
    rw [show (Real.sqrt 66 / 6) ^ 2 = (Real.sqrt 66) ^ 2 / 36 by ring]
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (66 : ℝ))]
    norm_num
  have h1 : 0 ≤ Real.sqrt ((11 : ℝ) / 6) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt 66 / 6 := by positivity
  nlinarith

example : Real.sqrt ((((1 : ℝ) / 5) + ((1 : ℝ) / 6)) / ((1 : ℝ) / 5)) = Real.sqrt 66 / 6 := by
  have hval : (((1 : ℝ) / 5) + ((1 : ℝ) / 6)) / ((1 : ℝ) / 5) = (11 : ℝ) / 6 := by norm_num
  rw [hval]
  exact hsqrt_eq
