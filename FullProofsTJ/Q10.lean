import Mathlib.Tactic

/-
  2026 天津卷 第10题（原卷答案）
  化简 (3+i)^2 = 9 + 6i + i^2 = 8 + 6i。
-/
example : (3 + Complex.I)^2 = (8 : ℂ) + 6 * Complex.I := by
  norm_num [Complex.ext_iff, pow_two]
