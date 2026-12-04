import Mathlib.Tactic

/-
  2026 北京卷 第4题（原卷完整结论）
  (a - x)^7 展开式中 x² 的系数为 35a³ = 280，求 a = 2，答案 A。
-/
example (a : ℝ) (h : 35 * a ^ 3 = 280) : a = 2 := by
  have h3 : a ^ 3 = 8 := by nlinarith
  have hfac : (a - 2) * (a ^ 2 + 2 * a + 4) = 0 := by
    calc
      (a - 2) * (a ^ 2 + 2 * a + 4) = a ^ 3 - 8 := by ring
      _ = 0 := by rw [h3]; norm_num
  have hpos : 0 < a ^ 2 + 2 * a + 4 := by
    nlinarith [sq_nonneg (a + 1)]
  have ha2 : a - 2 = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
  linarith
