import Mathlib.Tactic

/-
  2026 天津卷 第16题
  f(x) = sin(2x + π/6)
  (1) 最小正周期 π（下证 π 为周期；由 sin 的周期为 2π 可知其最小正周期为 π）
  (2) x∈[-π/6, π/12] 时，最大值 √3/2，最小值 -1/2
  (3) α∈(0,π/2)，sin α=√3/3 时，f(α) = (2√6+1)/6
-/

-- (1) π 是 f 的周期
example (x : ℝ) : Real.sin (2*(x + Real.pi) + Real.pi/6) = Real.sin (2*x + Real.pi/6) := by
  have hp := Real.sin_periodic (2*x + Real.pi/6)
  rw [← hp]
  congr 1
  ring

-- (1) 最小性：任一正周期 T 必 ≥ π
example (T : ℝ) (hTpos : 0 < T)
    (hper : ∀ x : ℝ, Real.sin (2*(x + T) + Real.pi/6) = Real.sin (2*x + Real.pi/6)) :
    Real.pi ≤ T := by
  have hval := hper (Real.pi/6)
  have hleft : Real.sin (2*(Real.pi/6 + T) + Real.pi/6) = 1 := by
    rw [hval]
    convert Real.sin_pi_div_two using 1
    ring_nf
  have hsin1 : Real.sin (2*T + Real.pi/2) = 1 := by
    convert hleft using 1
    ring_nf
  have hcos : Real.cos (2*T) = 1 := by
    rw [← Real.sin_add_pi_div_two]
    exact hsin1
  rcases (Real.cos_eq_one_iff (2*T)).1 hcos with ⟨n, hn⟩
  have hT_eq : T = (n:ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  have hnpos : 0 < n := by
    by_contra hnp
    have hnle : (n:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hnp)
    nlinarith [Real.pi_pos, hTpos]
  have hnge : (1:ℤ) ≤ n := by omega
  have hnreal : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnge
  nlinarith [Real.pi_pos]

-- (2) 区间上的上下界
example (x : ℝ) (hx1 : -(Real.pi/6) ≤ x) (hx2 : x ≤ Real.pi/12) :
    -(1:ℝ)/2 ≤ Real.sin (2*x + Real.pi/6) ∧ Real.sin (2*x + Real.pi/6) ≤ Real.sqrt 3/2 := by
  have hlow : -(Real.pi/2) ≤ 2*x + Real.pi/6 := by nlinarith [Real.pi_pos, hx1]
  have hup : 2*x + Real.pi/6 ≤ Real.pi/3 := by nlinarith [Real.pi_pos, hx2]
  constructor
  · have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ -(Real.pi/6) by nlinarith [Real.pi_pos])
      (show 2*x + Real.pi/6 ≤ Real.pi/2 by nlinarith [Real.pi_pos, hx2])
      (show -(Real.pi/6) ≤ 2*x + Real.pi/6 by nlinarith [Real.pi_pos, hx1])
    rw [Real.sin_neg, Real.sin_pi_div_six] at hmono
    norm_num at hmono ⊢
    exact hmono
  · have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two hlow
      (show Real.pi/3 ≤ Real.pi/2 by nlinarith [Real.pi_pos]) hup
    rw [Real.sin_pi_div_three] at hmono
    exact hmono

-- (2) 端点取到最值
example : Real.sin (2*(-(Real.pi/6)) + Real.pi/6) = -(1:ℝ)/2 := by
  rw [show 2*(-(Real.pi/6)) + Real.pi/6 = -(Real.pi/6) by ring, Real.sin_neg, Real.sin_pi_div_six]
  norm_num

example : Real.sin (2*(Real.pi/12) + Real.pi/6) = Real.sqrt 3/2 := by
  rw [show 2*(Real.pi/12) + Real.pi/6 = Real.pi/3 by ring, Real.sin_pi_div_three]

-- (3) 求值
example (α : ℝ) (hα0 : 0 < α) (hαpi : α < Real.pi/2) (hsin : Real.sin α = Real.sqrt 3/3) :
    Real.sin (2*α + Real.pi/6) = (2*Real.sqrt 6 + 1)/6 := by
  have hcospos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα0], hαpi⟩
  have hsin_sq : (Real.sin α)^2 = (1:ℝ)/3 := by
    rw [hsin, div_pow, Real.sq_sqrt]
    · norm_num
    · norm_num
  have hcos_sq : (Real.cos α)^2 = (2:ℝ)/3 := by
    nlinarith [Real.sin_sq_add_cos_sq α, hsin_sq]
  have hcos : Real.cos α = Real.sqrt 6/3 := by
    have hs : (Real.sqrt 6/3)^2 = (2:ℝ)/3 := by
      rw [div_pow, Real.sq_sqrt]
      · norm_num
      · norm_num
    have heq : (Real.cos α)^2 = (Real.sqrt 6/3)^2 := by rw [hs]; exact hcos_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · exact h
    · exfalso
      have hpos : 0 < Real.sqrt 6/3 := by positivity
      nlinarith
  have hsin2 : Real.sin (2*α) = 2*Real.sqrt 2/3 := by
    rw [Real.sin_two_mul, hsin, hcos]
    have hsqrt : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
      have hnon : 0 ≤ Real.sqrt 3 * Real.sqrt 6 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hs1 : (Real.sqrt 3 * Real.sqrt 6)^2 = 18 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
        norm_num
      have hs2 : (3 * Real.sqrt 2)^2 = 18 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      have heqSq : (Real.sqrt 3 * Real.sqrt 6)^2 = (3 * Real.sqrt 2)^2 := hs1.trans hs2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heqSq with h | h
      · exact h
      · exfalso
        have hpos : 0 < 3*Real.sqrt 2 := by positivity
        nlinarith
    calc
      2 * (Real.sqrt 3/3) * (Real.sqrt 6/3) = 2 * (Real.sqrt 3*Real.sqrt 6)/9 := by ring
      _ = 2 * (3*Real.sqrt 2)/9 := by rw [hsqrt]
      _ = 2*Real.sqrt 2/3 := by ring
  have hcos2 : Real.cos (2*α) = (1:ℝ)/3 := by
    rw [Real.cos_two_mul, hcos_sq]
    ring
  rw [Real.sin_add, hsin2, hcos2, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hsqrt : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  calc
    (2*Real.sqrt 2/3) * (Real.sqrt 3/2) + (1/3)*(1/2)
        = (Real.sqrt 2*Real.sqrt 3)/3 + 1/6 := by ring
    _ = Real.sqrt 6/3 + 1/6 := by rw [hsqrt]
    _ = (2*Real.sqrt 6+1)/6 := by ring
