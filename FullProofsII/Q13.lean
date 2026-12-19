import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 13 题（填空）
  原题：若函数 f(x) = 2^x + 2^(2-x) - m 有两个零点，则 m 的取值范围是 ___
  原卷答案：(4, +∞)
  推导：令 t = 2^x > 0，2^(2-x) = 4/t，方程 2^x+2^(2-x)-m=0 等价于 t + 4/t = m，
        即 t^2 - m t + 4 = 0 有两个正根 ⇔ m>4（Δ=m^2-16>0 且两根和 m>0）。
-/

-- 关键一步：t>0 时 t + 4/t ≥ 4，等号当 t=2
example (t : ℝ) (ht : 0 < t) : 4 ≤ t + 4 / t := by
  have hsq : 0 ≤ (t - 2) ^ 2 := sq_nonneg (t - 2)
  have hmul : 4 * t ≤ t * t + 4 := by nlinarith
  have htne : t ≠ 0 := ne_of_gt ht
  field_simp [htne]
  nlinarith

-- m>4 ⇔ 方程 t^2 - m t + 4 = 0 有两个正根
example (m : ℝ) :
    (4 < m) ↔ (∃ t1 t2 : ℝ, t1 ≠ t2 ∧ 0 < t1 ∧ 0 < t2 ∧
      t1^2 - m*t1 + 4 = 0 ∧ t2^2 - m*t2 + 4 = 0) := by
  constructor
  · intro hm
    let D := Real.sqrt (m^2 - 16)
    let t1 := (m - D) / 2
    let t2 := (m + D) / 2
    have hD2 : D^2 = m^2 - 16 := Real.sq_sqrt (by nlinarith)
    have hDlt : D < m := by
      have hmpos : 0 < m := by linarith
      nlinarith [hD2, Real.sqrt_nonneg (m^2-16)]
    have ht1pos : 0 < t1 := by dsimp [t1]; linarith
    have ht2pos : 0 < t2 := by dsimp [t2]; nlinarith [Real.sqrt_nonneg (m^2-16)]
    have htne : t1 ≠ t2 := by dsimp [t1, t2]; nlinarith [Real.sqrt_pos.2 (by nlinarith : 0 < m^2-16)]
    refine ⟨t1, t2, htne, ht1pos, ht2pos, ?_, ?_⟩
    · dsimp [t1]; nlinarith
    · dsimp [t2]; nlinarith
  · rintro ⟨t1, t2, hne, ht1, ht2, he1, he2⟩
    -- 两根之积 = 4，和 = m；用判别式或韦达
    have hsum : t1 + t2 = m := by
      -- (t1-t2)(m - (t1+t2)) = 0 由两方程相减
      have hdiff : (t1 - t2) * (m - (t1 + t2)) = 0 := by nlinarith
      have htnediff : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
      have hzero : m - (t1 + t2) = 0 := (mul_eq_zero.mp hdiff).resolve_left htnediff
      linarith
    have hprod : t1 * t2 = 4 := by nlinarith [he1, hsum]
    have hsqpos : 0 < (t1 - t2)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
