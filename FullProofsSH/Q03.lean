import Mathlib.Tactic

/-
  2026 上海卷 第3题（原卷完整结论）
  已知 sin α = 1/5，求 cos 2α。答案 23/25。
  用降幂公式 cos 2α = 1 - 2 sin²α = 1 - 2·(1/5)² = 23/25。
-/
example (α : ℝ) (h : Real.sin α = (1 : ℝ) / 5) : Real.cos (2 * α) = 23 / 25 := by
  rw [Real.cos_two_mul']
  have hsq := Real.sin_sq_add_cos_sq α
  rw [h] at hsq
  norm_num at hsq ⊢
  nlinarith [sq_nonneg (Real.cos α)]
