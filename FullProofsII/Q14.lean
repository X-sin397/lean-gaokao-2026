import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 14 题（填空）
  原题：已知球 O 的体积为 4 sqrt3 π，A,B,C,D 四点均在球 O 的球面上，
        △ABC 为等边三角形，DA=DB=DC=sqrt 2，则 △ABC 的面积为 ___
  原卷答案：5 sqrt3 / 4

  严格推导（坐标法）：球半径 R 满足 (4/3)πR^3 = 4√3π，故 R^2 = 3。
  设 △ABC 外心为原点、所在平面为 xy 平面，外接圆半径 r；
  D=(0,0,h)（h≠0），球心 O=(0,0,z0)。由 DA²=r²+h²=2，OA²=r²+z0²=3，
  OD²=(h-z0)²=3 联立得 h²=1/3，r²=5/3，故等边三角形面积 = (3√3/4) r² = 5√3/4。
-/

-- 球半径：R^2 = 3
example (R : ℝ) (hRpos : 0 < R)
    (hvol : (4/3 : ℝ) * Real.pi * R^3 = 4 * Real.sqrt 3 * Real.pi) :
    R^2 = 3 := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hR3 : R ^ 3 = 3 * Real.sqrt 3 := by
    field_simp [hpi] at hvol ⊢
    linarith
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hRpos' : 0 < R := hRpos
  nlinarith [sq_nonneg (R - Real.sqrt 3), Real.sqrt_nonneg 3]

-- 核心代数：由 r²+h²=2, r²+z0²=3, (h-z0)²=3 (h≠0) 推 r²=5/3
example (r h z0 : ℝ) (hh : h ≠ 0)
    (h1 : r^2 + h^2 = 2) (h2 : r^2 + z0^2 = 3) (h3 : (h - z0)^2 = 3) :
    r^2 = 5/3 := by
  have hz0 : z0 = (h^2 - 1) / h := by
    have : h^2 - h * z0 = 1 := by nlinarith [h1, h2, h3]
    field_simp [hh]
    nlinarith
  have hz0sq : z0^2 = 1 + h^2 := by nlinarith [h1, h2]
  have hh2 : h^2 = 1/3 := by
    rw [hz0] at hz0sq
    field_simp [hh] at hz0sq
    nlinarith
  nlinarith

-- 等边三角形（外接圆半径 r）的面积 = (3√3/4) r²；取 r²=5/3 得 5√3/4
example (r : ℝ) (hr2 : r^2 = 5/3) (_hrpos : 0 < r) :
    (3 * Real.sqrt 3 / 4) * r^2 = 5 * Real.sqrt 3 / 4 := by
  rw [hr2]
  ring
