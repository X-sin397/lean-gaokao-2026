import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Basic

/-
  2026 北京卷 第3题（原卷完整结论）
  双曲线 x²/a² - y²/4 = 1 的渐近线为 y = ±(2/3)x，a > 0，求 a = 3，答案 B。
-/
example (a : ℝ) (ha : 0 < a) (hasymp : 2 / a = 2 / 3) : a = 3 := by
  field_simp at hasymp
  linarith
