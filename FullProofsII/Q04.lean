import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 4 题
  原题：设双曲线 C: x^2/a^2 - y^2/b^2 = 1 (a>0,b>0) 经过点 (1,0) 和 (sqrt 7 / 2, 3)，
        则 C 的渐近线方程为？
  A. y = ± 3 sqrt 2 x   B. y = ± 2 sqrt 3 x   C. y = ± (sqrt 3 / 6) x   D. y = ± (sqrt 2 / 6) x
  原卷答案：B
-/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hP1 : (1 : ℝ) ^ 2 / a ^ 2 - (0 : ℝ) ^ 2 / b ^ 2 = 1)
    (hP2 : (Real.sqrt 7 / 2) ^ 2 / a ^ 2 - (3 : ℝ) ^ 2 / b ^ 2 = 1) :
    b / a = 2 * Real.sqrt 3 := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have ha2 : a ^ 2 = 1 := by
    simp only [one_pow, zero_pow (show (2 : ℕ) ≠ 0 by norm_num), zero_div, sub_zero,
      one_div] at hP1
    exact inv_eq_one.mp hP1
  have ha1 : a = 1 := by nlinarith [sq_pos_of_pos ha, ha2]
  have hb2 : b ^ 2 = 12 := by
    rw [ha2] at hP2
    have hsqrt7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hsq : (Real.sqrt 7 / 2) ^ 2 = 7 / 4 := by
      rw [div_pow, hsqrt7]
      norm_num
    rw [hsq] at hP2
    norm_num at hP2
    field_simp [hb_ne] at hP2
    nlinarith
  have hbpos : b = 2 * Real.sqrt 3 := by
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hs3, Real.sqrt_nonneg 3]
  rw [hbpos, ha1]
  norm_num
