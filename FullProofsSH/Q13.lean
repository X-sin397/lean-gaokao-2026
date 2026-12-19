import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
  2026 上海卷 第13题（原卷完整结论，选择题）
  设 a 为不为 1 的任意正实数，则 a · ³√a =
  A. a^(2/3)   B. a^(4/3)   C. a^(5/3)   D. a^(3/5)
  答案 B。
  ³√a = a^(1/3)（a>0），故 a·a^(1/3) = a^(1+1/3) = a^(4/3)。
-/
example (a : ℝ) (ha : 0 < a) : a * a ^ ((1 : ℝ) / 3) = a ^ ((4 : ℝ) / 3) := by
  have h := Real.rpow_add ha (1 : ℝ) ((1 : ℝ) / 3)
  rw [Real.rpow_one] at h
  rw [← h]
  norm_num
