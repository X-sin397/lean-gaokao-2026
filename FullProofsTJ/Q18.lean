import Mathlib.Tactic

/-
  2026 天津卷 第18题
  椭圆 C: x²/a²+y²/b²=1 (a>b>0)，离心率 1/2，被直线 x=b 截得线段长 √3。
  (1) 由 c=a/2 得 b²=3a²/4；x=b 处 y=±b/2，截得线段长 b=√3，故 b²=3, a²=4，
      标准方程 x²/4 + y²/3 = 1。
  (2) 斜率为 -√3 且与圆 x²+y²=3 相切的直线为 y=-√3x±2√3。
      两种情形分别得 P(2,0),Q(6/5,4√3/5) 与 P(-6/5,-4√3/5),Q(-2,0)，
      A(0,√3) 为上顶点，均得 k₁/k₂ = 3。
-/

-- (1) 由离心率与截线长求 a²,b²
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc2 : c^2 = a^2 - b^2) (he : c/a = (1:ℝ)/2)
    (hlen : 2 * Real.sqrt (b^2 * (1 - b^2/a^2)) = Real.sqrt 3) :
    a^2 = 4 ∧ b^2 = 3 := by
  have hc_expr : c = a/2 := by field_simp [ha.ne'] at he; nlinarith
  have hb2 : b^2 = 3*a^2/4 := by nlinarith [hc2, hc_expr]
  have hy2 : b^2 * (1 - b^2/a^2) = b^2/4 := by
    field_simp [ha.ne']
    nlinarith [hb2]
  rw [hy2] at hlen
  have hsqrt : Real.sqrt (b^2/4) = b/2 := by
    rw [show b^2/4 = (b/2)^2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hb (by norm_num))]
  rw [hsqrt] at hlen
  have hb_sq : b^2 = 3 := by
    have hs3 : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [hlen, hs3]
  constructor
  · nlinarith [hb2, hb_sq]
  · exact hb_sq

-- (2) 情形一 m = 2√3
example :
    let A : ℝ × ℝ := (0, Real.sqrt 3)
    let P : ℝ × ℝ := (2, 0)
    let Q : ℝ × ℝ := (6/5, 4*Real.sqrt 3/5)
    ((P.2 - A.2)/(P.1 - A.1)) / ((Q.2 - A.2)/(Q.1 - A.1)) = 3 := by
  norm_num
  field_simp
  ring

-- (2) 情形二 m = -2√3
example :
    let A : ℝ × ℝ := (0, Real.sqrt 3)
    let P : ℝ × ℝ := (-6/5, -4*Real.sqrt 3/5)
    let Q : ℝ × ℝ := (-2, 0)
    ((P.2 - A.2)/(P.1 - A.1)) / ((Q.2 - A.2)/(Q.1 - A.1)) = 3 := by
  norm_num
  field_simp
  ring

-- 验证情形一的交点确在椭圆与切线上
example : (2:ℝ)^2/4 + 0^2/3 = 1 ∧ (6/5:ℝ)^2/4 + (4*Real.sqrt 3/5)^2/3 = 1 := by
  constructor
  · norm_num
  · rw [show (4*Real.sqrt 3/5)^2 = 48/25 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num]
    norm_num
