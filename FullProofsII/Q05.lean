import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 5 题
  原题：已知棱台的上、下底面均是有一个内角为 60° 的菱形，上、下底面的边长分别为 2, 3，
        该棱台的高为 sqrt 3，则其体积为？
  A. 19/12   B. 19/6   C. 19/4   D. 19/2
  原卷答案：D
  推导：菱形面积 = a^2 sin60° = a^2 · sqrt3/2，故 S1 = 2 sqrt3，S2 = 9 sqrt3/2，
        sqrt(S1 S2) = 3 sqrt3；棱台体积 V = h/3 · (S1 + S2 + sqrt(S1 S2)) = 19/2。
-/
example :
    let h := Real.sqrt 3
    let S1 := (2 : ℝ) ^ 2 * Real.sqrt 3 / 2
    let S2 := (3 : ℝ) ^ 2 * Real.sqrt 3 / 2
    h / 3 * (S1 + S2 + Real.sqrt (S1 * S2)) = (19 : ℝ) / 2 := by
  dsimp
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hS1 : (2 : ℝ) ^ 2 * Real.sqrt 3 / 2 = 2 * Real.sqrt 3 := by ring
  have hS2 : (3 : ℝ) ^ 2 * Real.sqrt 3 / 2 = 9 * Real.sqrt 3 / 2 := by ring
  rw [hS1, hS2]
  have hprod : (2 * Real.sqrt 3) * (9 * Real.sqrt 3 / 2) = 27 := by
    nlinarith [hs3]
  rw [hprod]
  have hsqrt27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    rw [show (27 : ℝ) = 9 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
    norm_num
  rw [hsqrt27]
  nlinarith [hs3]
