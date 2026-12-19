import Mathlib.Tactic

/-
  2026 上海卷 第7题（原卷完整结论）
  已知 a² + 4b² = 1，求 |ab| 的最大值。答案 1/4。
  由 a²+4b² ≥ 2|a·2b| = 4|ab| 得 |ab| ≤ 1/4；
  当 a²=4b²（即 a=2b）时取等，此时代入得 8b²=1，可取 a=1/√2, b=1/(2√2)。
-/
example (a b : ℝ) (h : a ^ 2 + 4 * b ^ 2 = 1) : |a * b| ≤ 1 / 4 := by
  have hineq : (a ^ 2 + 4 * b ^ 2) ^ 2 ≥ 16 * (a * b) ^ 2 := by
    have hs : 0 ≤ (a ^ 2 - 4 * b ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  rw [h] at hineq
  have habs2 : |a * b| ^ 2 = (a * b) ^ 2 := sq_abs (a * b)
  have habsnonneg : 0 ≤ |a * b| := abs_nonneg _
  rw [← habs2] at hineq
  nlinarith [sq_nonneg (|a * b| - 1 / 4)]

example : ∃ a b : ℝ, a ^ 2 + 4 * b ^ 2 = 1 ∧ |a * b| = 1 / 4 := by
  use Real.sqrt 2 / 2
  use 1 / (2 * Real.sqrt 2)
  constructor
  · have hs : (Real.sqrt 2) ^ 2 = 2 := by norm_num
    field_simp
    nlinarith
  · have hs : (Real.sqrt 2) ^ 2 = 2 := by norm_num
    have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [abs_of_nonneg]
    · field_simp
      nlinarith
    · positivity
