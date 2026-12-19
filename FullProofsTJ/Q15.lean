import Mathlib.Tactic

/-
  2026 天津卷 第15题（原卷答案 ②④）
  抛物线 y²=2x 上，纵坐标为 p,q 的两点所连直线与 x 轴交点横坐标为 -pq/2。
  ① P 与焦点 (1/2,0) 重合 ⇒ y_A y_B = -1 ≠ -2，故①错；
  ② AB 与 CD 交 x 轴于同一点 P ⇒ y_A y_B = y_C y_D，故②对；
  ③ |OM||ON| = |OP|² 而非 2|OP|²，故③错；
  ④ 由 y_A y_B = y_C y_D 可推出 |y_A-y_C||OP| = |y_B-y_D||OM|，故④对；
  ⑤ 不成立（原卷答案）。
-/

-- 弦与 x 轴交点公式
example (p q : ℝ) (hpq : p + q ≠ 0) :
    p + (2/(p+q)) * (-(p*q)/2 - p^2/2) = 0 := by
  field_simp [hpq]
  ring

-- ① 错误：P 为焦点时 y_A y_B = -1
example (ya yb : ℝ) (h : -(ya*yb)/2 = (1:ℝ)/2) : ya*yb ≠ -2 := by
  nlinarith

-- ② 正确
example (ya yb yc yd : ℝ) (h : -(ya*yb)/2 = -(yc*yd)/2) : ya*yb = yc*yd := by
  nlinarith

-- ③ 错误：取 ya=1,yb=2,yc=1,yd=2 时 |OM||ON| ≠ 2|OP|²
example : |(-((1:ℝ)*1)/2)| * |(-((2:ℝ)*2)/2)| ≠ 2 * |(-((1:ℝ)*2)/2)|^2 := by
  norm_num

-- ④ 正确
example (ya yb yc yd : ℝ) (h : ya*yb = yc*yd) :
    |ya - yc| * |-(ya*yb)/2| = |yb - yd| * |-(ya*yc)/2| := by
  have hyd : yd * yc = ya * yb := by nlinarith [h]
  have hsq : (yb - yd)^2 * yc^2 = yb^2 * (ya - yc)^2 := by
    calc
      (yb - yd)^2 * yc^2 = (yb*yc - yd*yc)^2 := by ring
      _ = (yb*yc - ya*yb)^2 := by rw [hyd]
      _ = (yb*(yc - ya))^2 := by ring
      _ = yb^2 * (ya - yc)^2 := by ring
  have hkey : |yb - yd| * |yc| = |yb| * |ya - yc| := by
    have hsq' : (|yb - yd| * |yc|)^2 = (|yb| * |ya - yc|)^2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs]
      exact hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with heq | heq
    · exact heq
    · have hn1 : 0 ≤ |yb - yd| * |yc| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hn2 : 0 ≤ |yb| * |ya - yc| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hz : |yb - yd| * |yc| = 0 := by nlinarith
      have hz2 : |yb| * |ya - yc| = 0 := by nlinarith
      rw [hz, hz2]
  have hkey' : |ya - yc| * |yb| = |yb - yd| * |yc| := by
    rw [mul_comm, hkey, mul_comm]
  calc
    |ya - yc| * |-(ya*yb)/2| = |ya - yc| * (|ya| * |yb| / 2) := by
      rw [abs_div, abs_neg, abs_mul]
      norm_num
    _ = |ya| * (|ya - yc| * |yb|) / 2 := by ring
    _ = |ya| * (|yb - yd| * |yc|) / 2 := by rw [hkey']
    _ = |yb - yd| * (|ya| * |yc| / 2) := by ring
    _ = |yb - yd| * |-(ya*yc)/2| := by
      rw [abs_div, abs_neg, abs_mul]
      norm_num
