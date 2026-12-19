import Mathlib.Tactic

/-
  2026 天津卷 第12题（原卷答案 3√15/16）
  在 △ABC 中，BC=4，AC=3，cos A=-1/4，求 sin B。
  取坐标 A(0,0), C(3,0), B(u,v) (v>0)。设 d=|AB|=√(u²+v²)。
  由 cos A=u/d=-1/4 得 u=-d/4；由 BC=4 得 d²+3d/2+9=16，解出 d=2。
  于是 u=-1/2，v²=15/4，v=√15/2。
  由向量叉积，sin B = |BA×BC|/(|BA||BC|) = 3v/(2·4) = 3√15/16。
-/
example (u v : ℝ) (hv : 0 < v)
    (hcos : u / Real.sqrt (u^2 + v^2) = -(1:ℝ)/4)
    (hBC : (u - 3)^2 + v^2 = 16) :
    |(-u)*(-v) - (-v)*(3-u)| / (Real.sqrt (u^2+v^2) * Real.sqrt ((3-u)^2+v^2))
      = 3 * Real.sqrt 15 / 16 := by
  let d : ℝ := Real.sqrt (u^2 + v^2)
  have hdpos : 0 < d := by
    dsimp [d]
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg u, sq_nonneg v, hv]
  have hdsq : d^2 = u^2 + v^2 := by
    dsimp [d]
    rw [Real.sq_sqrt]
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hsqrtne : Real.sqrt (u^2 + v^2) ≠ 0 := by
    dsimp [d] at hdpos
    exact ne_of_gt hdpos
  have hcos' : u = -d/4 := by
    dsimp [d]
    field_simp [hsqrtne] at hcos
    nlinarith
  have hquad : d^2 + (3:ℝ)*d/2 - 7 = 0 := by
    nlinarith [hBC, hdsq, hcos']
  have hfac : (d - 2) * (2*d + 7) = 0 := by nlinarith [hquad]
  have hd : d = 2 := by nlinarith [hfac, hdpos]
  have hu : u = -(1:ℝ)/2 := by nlinarith [hcos', hd]
  have hv2 : v^2 = (15:ℝ)/4 := by nlinarith [hdsq, hu, hd]
  have hv_eq : v = Real.sqrt 15 / 2 := by
    have hs : (Real.sqrt 15 / 2)^2 = (15:ℝ)/4 := by
      rw [div_pow, Real.sq_sqrt]
      · norm_num
      · norm_num
    have heq : v^2 = (Real.sqrt 15 / 2)^2 := by rw [hs]; exact hv2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · exact h
    · exfalso
      have hpos : 0 < Real.sqrt 15 / 2 := by positivity
      nlinarith
  rw [hu]
  have hsqrt1 : Real.sqrt ((-(1:ℝ)/2)^2 + v^2) = 2 := by
    rw [show (-(1:ℝ)/2)^2 + v^2 = (2:ℝ)^2 by nlinarith [hv2]]
    rw [Real.sqrt_sq_eq_abs]
    norm_num
  have hsqrt2 : Real.sqrt ((3 - (-(1:ℝ)/2))^2 + v^2) = 4 := by
    rw [show (3 - (-(1:ℝ)/2))^2 + v^2 = (4:ℝ)^2 by nlinarith [hv2]]
    rw [Real.sqrt_sq_eq_abs]
    norm_num
  rw [hsqrt1, hsqrt2]
  have hnum : |(-(-(1:ℝ)/2))*(-v) - (-v)*(3 - (-(1:ℝ)/2))| = 3*v := by
    rw [abs_of_pos]
    · ring
    · nlinarith [hv]
  rw [hnum, hv_eq]
  ring
