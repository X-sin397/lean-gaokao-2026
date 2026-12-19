import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 9 题（多选）
  原题：已知 ⊙O: x^2+y^2=1，⊙A: x^2+y^2-6x-8y+k=0，则
  A. 点 A 的坐标为 (-3,-4)
  B. 当 k=9 时，⊙A 与 x 轴相切
  C. 当 k=-11 时，⊙O 与 ⊙A 相切
  D. 当 ⊙O 与 ⊙A 相交时，两个交点所在直线的方程为 6x+8y-k-2=0
  原卷答案：BC
  说明：⊙A 配方为 (x-3)^2+(y-4)^2 = 25-k，圆心 (3,4)，半径 sqrt(25-k)。
-/

-- A 错误：圆心是 (3,4) 而非 (-3,-4)
example : ((-3 : ℝ), (-4 : ℝ)) ≠ ((3 : ℝ), (4 : ℝ)) := by norm_num

-- B 正确：k=9 时半径 = 4 = |圆心纵坐标|，与 x 轴相切
example : Real.sqrt (25 - 9) = |(4 : ℝ)| := by norm_num [Real.sqrt_sq_eq_abs]

-- C 正确：k=-11 时 ⊙A 半径 6，圆心距 5 = |6-1|，内切
example : Real.sqrt (25 - (-11)) = (6 : ℝ) ∧
    Real.sqrt ((3 : ℝ)^2 + 4^2) = (5 : ℝ) ∧
    (6 : ℝ) - 1 = 5 := by
  norm_num [Real.sqrt_sq_eq_abs]

-- D 错误：相交弦所在直线（根轴）为 6x+8y-k-1=0，而非 -2=0
example (x y k : ℝ)
    (hO : x^2 + y^2 = 1) (hA : x^2 + y^2 - 6*x - 8*y + k = 0) :
    6*x + 8*y - k - 1 = 0 := by
  nlinarith
