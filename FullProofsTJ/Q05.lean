import Mathlib.Tactic

/-
  2026 天津卷 第5题（原卷答案 D）
  正方体 ABCD-A₁B₁C₁D₁，取坐标
    A(0,0,0), B(1,0,0), C(1,1,0), D(0,1,0),
    A₁(0,0,1), B₁(1,0,1), C₁(1,1,1), D₁(0,1,1)。
  (A) AC ∥ A₁C₁：方向向量相同，正确。
  (B) CC₁ ⊥ 面 ABC：CC₁ 与 AB、AD 均垂直，正确。
  (C) 面 ACD₁ ∥ 面 A₁C₁B：两法向量 (1,-1,1) 与 (-1,1,-1) 平行，正确。
  (D) 面 ADD₁ ⊥ 面 ACD₁：法向量 (1,0,0) 与 (1,-1,1) 点积为 1 ≠ 0，故不垂直，错误。
-/

-- (A) 方向向量相同
example : (![1,1,0] : Fin 3 → ℝ) = ![1,1,0] := by rfl

-- (B) CC₁ 与底面两条方向向量垂直
example : dotProduct (![0,0,1] : Fin 3 → ℝ) ![1,0,0] = 0 ∧
    dotProduct (![0,0,1] : Fin 3 → ℝ) ![0,1,0] = 0 := by
  norm_num [dotProduct, Fin.sum_univ_three]

-- (C) 两平面法向量平行
example : (![-1,1,-1] : Fin 3 → ℝ) = -(![1,-1,1]) := by
  ext i
  fin_cases i <;> norm_num

-- (D) 面 ADD₁ 法向量 (1,0,0) 与面 ACD₁ 法向量 (1,-1,1) 点积非零，故不垂直
example : dotProduct (![1,0,0] : Fin 3 → ℝ) ![1,-1,1] ≠ 0 := by
  norm_num [dotProduct, Fin.sum_univ_three]
