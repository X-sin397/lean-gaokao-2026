import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt

/-
  2026 北京卷 第2题（原卷完整结论）
  z1 = 3 - 2i, z2 = -1 + 4i，求 |z1 + z2| = 2√2，答案 A。
-/
example : ‖(3 - 2 * Complex.I : ℂ) + (-1 + 4 * Complex.I)‖ = 2 * Real.sqrt 2 := by
  have hz : (3 - 2 * Complex.I : ℂ) + (-1 + 4 * Complex.I) = (2 : ℂ) + 2 * Complex.I := by
    norm_num [Complex.ext_iff]
  rw [hz]
  rw [Complex.norm_def]
  norm_num [Complex.normSq_apply]
  rw [show Real.sqrt 8 = 2 * Real.sqrt 2 by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num]
