import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-
  2026 北京卷 第11题（原卷完整结论）
  直线 ax+y=0 与圆 (x-2)²+(y-2)²=4 相切 ⟹ a=0。
-/
example (a : ℝ) (h : |2 * a + 2| / Real.sqrt (a ^ 2 + 1) = 2) : a = 0 := by
  have hs : 0 < Real.sqrt (a ^ 2 + 1) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg a])
  have h' : |2 * a + 2| = 2 * Real.sqrt (a ^ 2 + 1) := by
    calc
      |2 * a + 2| = (|2 * a + 2| / Real.sqrt (a ^ 2 + 1)) * Real.sqrt (a ^ 2 + 1) := by
        field_simp [hs.ne']
      _ = 2 * Real.sqrt (a ^ 2 + 1) := by rw [h]
  have habs : (2 * a + 2) ^ 2 = (2 * Real.sqrt (a ^ 2 + 1)) ^ 2 := by
    rw [← sq_abs, h']
  have hsqrt : (Real.sqrt (a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by nlinarith [sq_nonneg a])
  nlinarith
