import Mathlib.Tactic

/-
  2026 天津卷 第4题（原卷答案 C）
  图象过原点、为奇函数，且 x=1 处函数值为负、x=1/2 处为正。
  四个候选：
    A: x + sin(πx)  在 x=1 处为 1 > 0，与图象不符；
    B: x - sin(πx)  在 x=1/2 处为 1/2 - 1 < 0，与图象不符；
    D: x·sin(πx)    在 x=1 处为 0，与图象不符；
    C: -x + sin(πx) 满足全部特征，且为奇函数。
-/
example : (-(1 : ℝ) + Real.sin Real.pi < 0) ∧
    (-(1 / 2 : ℝ) + Real.sin (Real.pi / 2) > 0) ∧
    ¬ ((1 : ℝ) + Real.sin Real.pi < 0) ∧
    ¬ ((1 : ℝ) - Real.sin Real.pi < 0) ∧
    ¬ ((1 : ℝ) * Real.sin Real.pi < 0) := by
  norm_num [Real.sin_pi, Real.sin_pi_div_two]

example (x : ℝ) : -(-x) + Real.sin (Real.pi * (-x)) = -(-x + Real.sin (Real.pi * x)) := by
  rw [show Real.pi * (-x) = -(Real.pi * x) by ring, Real.sin_neg]
  ring
