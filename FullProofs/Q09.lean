import Mathlib.Tactic

/-
  2026 北京卷 第9题（原卷完整结论）
  高一总人数 > 高二总人数，去甲总数 > 去乙总数 ⟹ 去甲高一 > 去乙高二，答案 B。
-/
example (A B C D : ℝ) (h1 : A + B > C + D) (h2 : A + C > B + D) : A > D := by
  linarith
