import Mathlib.Tactic

/-
  2026 上海卷 第16题（原卷完整结论，选择题）
  正方体 ABCD-A₁B₁C₁D₁，A 为原点，绕体对角线 AC₁ 旋转一周，点 C 经过几个卦限？
  A.1  B.3  C.4  D.7
  答案 A（1 个）。
  设棱长 a>0，A=(0,0,0)，C₁=(a,a,a)，轴方向 (1,1,1)，C=(a,a,0)。
  C 绕轴旋转的轨迹圆位于过 C 且垂直于 (1,1,1) 的平面内；圆上任意点 P 满足
  P 在轴上的投影为圆心 O=(2a/3,2a/3,2a/3)，半径 r=√6/3·a。
  圆上每坐标 ∈ [2a/3 − r·√(2/3), 2a/3 + r·√(2/3)] = [0, 4a/3]，恒 ≥ 0。
  故轨迹整圈落在第一卦限（含边界），只经过 1 个卦限。
  本文件用坐标严格证明：圆上任意点坐标均 ≥ 0。
-/

example (a : ℝ) (ha : 0 < a) :
    let O : ℝ × ℝ × ℝ := (2 * a / 3, 2 * a / 3, 2 * a / 3)
    let r2 : ℝ := 2 * a ^ 2 / 3   -- r² = (√6/3 a)² = 2a²/3
    ∀ P : ℝ × ℝ × ℝ,
      -- P 在圆上：到圆心距离平方 = r²，且圆心投影方向为 (1,1,1) 的法平面
      (P.1 - O.1) ^ 2 + (P.2.1 - O.2.1) ^ 2 + (P.2.2 - O.2.2) ^ 2 = r2 →
      (P.1 + P.2.1 + P.2.2) = 2 * a →
      0 ≤ P.1 ∧ 0 ≤ P.2.1 ∧ 0 ≤ P.2.2 := by
  intro O r2 P hdist hsum
  -- 记 u = x−2a/3, v = y−2a/3, w = z−2a/3，则 u+v+w=0，u²+v²+w²=2a²/3
  let u := P.1 - 2 * a / 3
  let v := P.2.1 - 2 * a / 3
  let w := P.2.2 - 2 * a / 3
  have huvwsum : u + v + w = 0 := by
    dsimp [u, v, w]
    linarith
  have huvwsq : u ^ 2 + v ^ 2 + w ^ 2 = 2 * a ^ 2 / 3 := by
    dsimp [u, v, w] at hdist ⊢
    exact hdist
  -- u² ≤ 4a²/9
  have hu_bound : u ^ 2 ≤ 4 * a ^ 2 / 9 := by
    have hvw : v + w = -u := by linarith
    have hineq : (v + w) ^ 2 ≤ 2 * (v ^ 2 + w ^ 2) := by
      nlinarith [sq_nonneg (v - w)]
    rw [hvw] at hineq
    nlinarith
  have hv_bound : v ^ 2 ≤ 4 * a ^ 2 / 9 := by
    have huw : u + w = -v := by linarith
    have hineq : (u + w) ^ 2 ≤ 2 * (u ^ 2 + w ^ 2) := by
      nlinarith [sq_nonneg (u - w)]
    rw [huw] at hineq
    nlinarith
  have hw_bound : w ^ 2 ≤ 4 * a ^ 2 / 9 := by
    have huv : u + v = -w := by linarith
    have hineq : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (u - v)]
    rw [huv] at hineq
    nlinarith
  have htwothirds : 0 ≤ 2 * a / 3 := by positivity
  have hu_ge : -(2 * a / 3) ≤ u := by
    have hsq : u ^ 2 ≤ (2 * a / 3) ^ 2 := by nlinarith
    have habs : |u| ≤ 2 * a / 3 := by
      have := (sq_le_sq.mp hsq)
      rwa [abs_of_nonneg htwothirds] at this
    exact (abs_le.mp habs).1
  have hv_ge : -(2 * a / 3) ≤ v := by
    have hsq : v ^ 2 ≤ (2 * a / 3) ^ 2 := by nlinarith
    have habs : |v| ≤ 2 * a / 3 := by
      have := (sq_le_sq.mp hsq)
      rwa [abs_of_nonneg htwothirds] at this
    exact (abs_le.mp habs).1
  have hw_ge : -(2 * a / 3) ≤ w := by
    have hsq : w ^ 2 ≤ (2 * a / 3) ^ 2 := by nlinarith
    have habs : |w| ≤ 2 * a / 3 := by
      have := (sq_le_sq.mp hsq)
      rwa [abs_of_nonneg htwothirds] at this
    exact (abs_le.mp habs).1
  dsimp [u, v, w] at hu_ge hv_ge hw_ge
  constructor
  · linarith
  constructor <;> linarith
