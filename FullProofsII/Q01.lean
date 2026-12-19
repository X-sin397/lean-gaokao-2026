import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 1 题
  原题：(1 - 3i)^2 =
  A. -8 + 6i   B. -8 - 6i   C. 8 + 6i   D. 8 - 6i
  原卷答案：B
-/
example : ((1 : ℂ) - 3 * Complex.I) ^ 2 = -8 - 6 * Complex.I := by
  norm_num [Complex.ext_iff, pow_two, Complex.mul_re, Complex.mul_im]
