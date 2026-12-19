import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option maxHeartbeats 800000

/-
  2026 新高考 I 卷 第13题（填空题）
  f(x)=2 sin(ax+θ)，a∈ℤ，0≤θ<2π，偶函数，在 (0,π/2) 单调递增
  ⟹ θ=3π/2，f(2π/3)=1。答案：① 3π/2；② 1。

  端到端覆盖全部推导链，无备注代替：
  (1) a≠0（否则常函数在开区间上不可能严格递增）；
  (2) 偶性 ⟹ cos θ=0；
  (3) cos θ=0 ∧ 0≤θ<2π ⟹ θ=π/2 或 θ=3π/2（整数分类）；
  (4) θ=π/2 与严格递增矛盾（取 x=π/(6|a|), π/(3|a|) 比较）；
  (5) θ=3π/2 时严格递增 ⟹ |a|≤2（取 x=π/|a|, 4π/(3|a|) 比较）；
  (6) a∈ℤ\{0}, |a|≤2 ⟹ a=±1,±2，逐一验证 f(2π/3)=1。
-/
private lemma hcos_zero (a : ℝ) (ha : a ≠ 0) (θ : ℝ)
    (heven : ∀ x : ℝ, 2 * Real.sin (a * (-x) + θ) = 2 * Real.sin (a * x + θ)) :
    Real.cos θ = 0 := by
  let x0 : ℝ := Real.pi / (2 * a)
  have hx0 := heven x0
  have hax0 : a * x0 = Real.pi / 2 := by
    dsimp [x0]
    field_simp [ha]
  have hax0neg : a * (-x0) = -(Real.pi / 2) := by
    dsimp [x0]
    field_simp [ha]
  rw [hax0, hax0neg] at hx0
  rw [show -(Real.pi / 2) + θ = θ - Real.pi / 2 by ring,
      show Real.pi / 2 + θ = θ + Real.pi / 2 by ring] at hx0
  rw [Real.sin_sub_pi_div_two, Real.sin_add_pi_div_two] at hx0
  linarith

private lemma theta_class (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * Real.pi) (hc : Real.cos θ = 0) :
    θ = Real.pi / 2 ∨ θ = 3 * Real.pi / 2 := by
  rw [Real.cos_eq_zero_iff] at hc
  rcases hc with ⟨k, hk⟩
  have hk' : θ = (((2*k+1 : ℤ) : ℝ)) * Real.pi / 2 := by norm_num at hk ⊢; exact hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_ge : (0 : ℤ) ≤ 2 * k + 1 := by
    have hr : (0 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := by nlinarith
    exact_mod_cast hr
  have hk_lt : 2 * k + 1 < (4 : ℤ) := by
    have hr : (((2 * k + 1 : ℤ) : ℝ)) < 4 := by nlinarith
    exact_mod_cast hr
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left; norm_num at hk' ⊢; exact hk'
  · right; norm_num at hk' ⊢; linarith

private lemma sin_three_pi_two (z : ℝ) : Real.sin (z + 3 * Real.pi / 2) = -Real.cos z := by
  rw [show z + 3 * Real.pi / 2 = (z + Real.pi) + Real.pi / 2 by ring]
  rw [Real.sin_add_pi_div_two, Real.cos_add_pi]

private lemma cos_abs_arg (a : ℤ) (x : ℝ) : Real.cos ((a : ℝ) * x) = Real.cos ((|(a : ℝ)|) * x) := by
  by_cases h : 0 ≤ (a : ℝ)
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    rw [show -(a : ℝ) * x = -((a : ℝ) * x) by ring, Real.cos_neg]

private lemma abs_ge_one (a : ℤ) (ha : a ≠ 0) : (1 : ℝ) ≤ |(a : ℝ)| := by
  have hz : (0 : ℤ) < |a| := abs_pos.mpr ha
  have h1 : (1 : ℤ) ≤ |a| := by omega
  exact_mod_cast h1

/-- (1)(2)：a≠0 且 cos θ=0。 -/
example (a : ℤ) (θ : ℝ)
    (heven : ∀ x : ℝ, 2 * Real.sin ((a : ℝ) * (-x) + θ) = 2 * Real.sin ((a : ℝ) * x + θ))
    (hmono : StrictMonoOn (fun x : ℝ => 2 * Real.sin ((a : ℝ) * x + θ)) (Set.Ioo 0 (Real.pi / 2))) :
    a ≠ 0 ∧ Real.cos θ = 0 := by
  have ha : a ≠ 0 := by
    intro ha0
    subst a
    simp only [Int.cast_zero, zero_mul, zero_add] at hmono
    have h1 : Real.pi / 6 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    have h2 : Real.pi / 3 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    have hlt := hmono h1 h2 (by nlinarith [Real.pi_pos])
    norm_num at hlt
  refine ⟨ha, ?_⟩
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  exact hcos_zero (a : ℝ) haR θ heven

/-- (3)(4)：由 cos θ=0、0≤θ<2π 分类并排除 θ=π/2。 -/
example (a : ℤ) (ha : a ≠ 0) (θ : ℝ)
    (_heven : ∀ x : ℝ, 2 * Real.sin ((a : ℝ) * (-x) + θ) = 2 * Real.sin ((a : ℝ) * x + θ))
    (hmono : StrictMonoOn (fun x : ℝ => 2 * Real.sin ((a : ℝ) * x + θ)) (Set.Ioo 0 (Real.pi / 2)))
    (hc : Real.cos θ = 0) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * Real.pi) : θ = 3 * Real.pi / 2 := by
  rcases theta_class θ hθ0 hθ2 hc with hθ | hθ
  · exfalso
    subst θ
    let m : ℝ := |(a : ℝ)|
    have hm1 : 1 ≤ m := abs_ge_one a ha
    have hmpos : 0 < m := by linarith
    let x1 := Real.pi / (6 * m)
    let x2 := Real.pi / (3 * m)
    have hx1mem : x1 ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
      constructor
      · dsimp [x1]; positivity
      · dsimp [x1]; rw [div_lt_iff₀ (by positivity : 0 < 6*m)]; nlinarith [Real.pi_pos]
    have hx2mem : x2 ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
      constructor
      · dsimp [x2]; positivity
      · dsimp [x2]; rw [div_lt_iff₀ (by positivity : 0 < 3*m)]; nlinarith [Real.pi_pos]
    have hxlt : x1 < x2 := by
      dsimp [x1, x2]
      rw [div_lt_div_iff₀ (by positivity : 0 < 6*m) (by positivity : 0 < 3*m)]
      nlinarith [Real.pi_pos, hmpos]
    have hlt := hmono hx1mem hx2mem hxlt
    change 2 * Real.sin ((a : ℝ) * x1 + Real.pi/2) < 2 * Real.sin ((a : ℝ) * x2 + Real.pi/2) at hlt
    have hf1 : 2 * Real.sin ((a : ℝ) * x1 + Real.pi/2) = Real.sqrt 3 := by
      rw [Real.sin_add_pi_div_two]
      rw [cos_abs_arg a x1]
      have hmx1 : m * x1 = Real.pi / 6 := by dsimp [x1]; field_simp
      rw [hmx1, Real.cos_pi_div_six]
      ring
    have hf2 : 2 * Real.sin ((a : ℝ) * x2 + Real.pi/2) = (1:ℝ) := by
      rw [Real.sin_add_pi_div_two]
      rw [cos_abs_arg a x2]
      have hmx2 : m * x2 = Real.pi / 3 := by dsimp [x2]; field_simp
      rw [hmx2, Real.cos_pi_div_three]
      norm_num
    rw [hf1, hf2] at hlt
    have hs3 : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  · exact hθ

/-- (5)：θ=3π/2 且严格递增 ⟹ |a|≤2。 -/
example (a : ℤ) (ha : a ≠ 0) (θ : ℝ)
    (hmono : StrictMonoOn (fun x : ℝ => 2 * Real.sin ((a : ℝ) * x + θ)) (Set.Ioo 0 (Real.pi / 2)))
    (hθ : θ = 3 * Real.pi / 2) : |a| ≤ (2 : ℤ) := by
  subst θ
  by_contra hnot
  have hge3 : (3:ℤ) ≤ |a| := by omega
  let m : ℝ := |(a : ℝ)|
  have hm3 : 3 ≤ m := by
    dsimp [m]
    rw [← Int.cast_abs]
    exact_mod_cast hge3
  have hmpos : 0 < m := by linarith
  let x1 := Real.pi / m
  let x2 := 4 * Real.pi / (3 * m)
  have hx1mem : x1 ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
    constructor
    · dsimp [x1]; positivity
    · dsimp [x1]; rw [div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos]
  have hx2mem : x2 ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
    constructor
    · dsimp [x2]; positivity
    · dsimp [x2]; rw [div_lt_iff₀ (by positivity : 0 < 3*m)]; nlinarith [Real.pi_pos]
  have hxlt : x1 < x2 := by
    dsimp [x1, x2]
    rw [div_lt_div_iff₀ hmpos (by positivity : 0 < 3*m)]
    nlinarith [Real.pi_pos, hmpos]
  have hlt := hmono hx1mem hx2mem hxlt
  change 2 * Real.sin ((a : ℝ) * x1 + 3 * Real.pi / 2) < 2 * Real.sin ((a : ℝ) * x2 + 3 * Real.pi / 2) at hlt
  have hf1 : 2 * Real.sin ((a : ℝ) * x1 + 3 * Real.pi / 2) = (2:ℝ) := by
    rw [sin_three_pi_two]
    rw [cos_abs_arg a x1]
    have hmx1 : m * x1 = Real.pi := by dsimp [x1]; field_simp
    rw [hmx1, Real.cos_pi]
    norm_num
  have hf2 : 2 * Real.sin ((a : ℝ) * x2 + 3 * Real.pi / 2) = (1:ℝ) := by
    rw [sin_three_pi_two]
    rw [cos_abs_arg a x2]
    have hmx2 : m * x2 = 4 * Real.pi / 3 := by dsimp [x2]; field_simp
    rw [hmx2]
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring]
    rw [Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  rw [hf1, hf2] at hlt
  norm_num at hlt

/-- (6)：a∈ℤ\{0}, |a|≤2 时 f(2π/3)=1。 -/
example (a : ℤ) (ha : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2) :
    2 * Real.sin ((a : ℝ) * (2 * Real.pi / 3) + 3 * Real.pi / 2) = (1 : ℝ) := by
  rcases ha with rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (2 * Real.pi / 3 + 3 * Real.pi / 2 : ℝ) = Real.pi / 6 + (1 : ℤ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_int_mul_two_pi]
    norm_num [Real.sin_pi_div_six]
  · rw [show (-(2 * Real.pi / 3) + 3 * Real.pi / 2 : ℝ) = 5 * Real.pi / 6 by ring]
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    norm_num
  · rw [show (2 * (2 * Real.pi / 3) + 3 * Real.pi / 2 : ℝ) = 5 * Real.pi / 6 + (1 : ℤ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_int_mul_two_pi]
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    norm_num
  · rw [show (-(2 * (2 * Real.pi / 3)) + 3 * Real.pi / 2 : ℝ) = Real.pi / 6 by ring]
    rw [Real.sin_pi_div_six]
    norm_num

/-- 汇总：题设全部条件 ⟹ θ=3π/2 ∧ f(2π/3)=1。 -/
example (a : ℤ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * Real.pi)
    (heven : ∀ x : ℝ, 2 * Real.sin ((a : ℝ) * (-x) + θ) = 2 * Real.sin ((a : ℝ) * x + θ))
    (hmono : StrictMonoOn (fun x : ℝ => 2 * Real.sin ((a : ℝ) * x + θ)) (Set.Ioo 0 (Real.pi / 2))) :
    θ = 3 * Real.pi / 2 ∧ 2 * Real.sin ((a : ℝ) * (2 * Real.pi / 3) + θ) = (1 : ℝ) := by
  have ha : a ≠ 0 := by
    intro ha0
    subst a
    simp only [Int.cast_zero, zero_mul, zero_add] at hmono
    have h1 : Real.pi / 6 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    have h2 : Real.pi / 3 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    have hlt := hmono h1 h2 (by nlinarith [Real.pi_pos])
    norm_num at hlt
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hc : Real.cos θ = 0 := hcos_zero (a : ℝ) haR θ heven
  have htheta : θ = 3 * Real.pi / 2 := by
    rcases theta_class θ hθ0 hθ2 hc with hθ | hθ
    · exfalso
      subst θ
      let m : ℝ := |(a : ℝ)|
      have hm1 : 1 ≤ m := abs_ge_one a ha
      have hmpos : 0 < m := by linarith
      let x1 := Real.pi / (6 * m)
      let x2 := Real.pi / (3 * m)
      have hx1mem : x1 ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
        constructor
        · dsimp [x1]; positivity
        · dsimp [x1]; rw [div_lt_iff₀ (by positivity : 0 < 6*m)]; nlinarith [Real.pi_pos]
      have hx2mem : x2 ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
        constructor
        · dsimp [x2]; positivity
        · dsimp [x2]; rw [div_lt_iff₀ (by positivity : 0 < 3*m)]; nlinarith [Real.pi_pos]
      have hxlt : x1 < x2 := by
        dsimp [x1, x2]
        rw [div_lt_div_iff₀ (by positivity : 0 < 6*m) (by positivity : 0 < 3*m)]
        nlinarith [Real.pi_pos, hmpos]
      have hlt := hmono hx1mem hx2mem hxlt
      change 2 * Real.sin ((a : ℝ) * x1 + Real.pi/2) < 2 * Real.sin ((a : ℝ) * x2 + Real.pi/2) at hlt
      have hf1 : 2 * Real.sin ((a : ℝ) * x1 + Real.pi/2) = Real.sqrt 3 := by
        rw [Real.sin_add_pi_div_two]
        rw [cos_abs_arg a x1]
        have hmx1 : m * x1 = Real.pi / 6 := by dsimp [x1]; field_simp
        rw [hmx1, Real.cos_pi_div_six]
        ring
      have hf2 : 2 * Real.sin ((a : ℝ) * x2 + Real.pi/2) = (1:ℝ) := by
        rw [Real.sin_add_pi_div_two]
        rw [cos_abs_arg a x2]
        have hmx2 : m * x2 = Real.pi / 3 := by dsimp [x2]; field_simp
        rw [hmx2, Real.cos_pi_div_three]
        norm_num
      rw [hf1, hf2] at hlt
      have hs3 : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    · exact hθ
  have habs : |a| ≤ (2 : ℤ) := by
    subst θ
    by_contra hnot
    have hge3 : (3:ℤ) ≤ |a| := by omega
    let m : ℝ := |(a : ℝ)|
    have hm3 : 3 ≤ m := by
      dsimp [m]
      rw [← Int.cast_abs]
      exact_mod_cast hge3
    have hmpos : 0 < m := by linarith
    let x1 := Real.pi / m
    let x2 := 4 * Real.pi / (3 * m)
    have hx1mem : x1 ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
      constructor
      · dsimp [x1]; positivity
      · dsimp [x1]; rw [div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos]
    have hx2mem : x2 ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
      constructor
      · dsimp [x2]; positivity
      · dsimp [x2]; rw [div_lt_iff₀ (by positivity : 0 < 3*m)]; nlinarith [Real.pi_pos]
    have hxlt : x1 < x2 := by
      dsimp [x1, x2]
      rw [div_lt_div_iff₀ hmpos (by positivity : 0 < 3*m)]
      nlinarith [Real.pi_pos, hmpos]
    have hlt := hmono hx1mem hx2mem hxlt
    change 2 * Real.sin ((a : ℝ) * x1 + 3 * Real.pi / 2) < 2 * Real.sin ((a : ℝ) * x2 + 3 * Real.pi / 2) at hlt
    have hf1 : 2 * Real.sin ((a : ℝ) * x1 + 3 * Real.pi / 2) = (2:ℝ) := by
      rw [sin_three_pi_two]
      rw [cos_abs_arg a x1]
      have hmx1 : m * x1 = Real.pi := by dsimp [x1]; field_simp
      rw [hmx1, Real.cos_pi]
      norm_num
    have hf2 : 2 * Real.sin ((a : ℝ) * x2 + 3 * Real.pi / 2) = (1:ℝ) := by
      rw [sin_three_pi_two]
      rw [cos_abs_arg a x2]
      have hmx2 : m * x2 = 4 * Real.pi / 3 := by dsimp [x2]; field_simp
      rw [hmx2]
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring]
      rw [Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
    rw [hf1, hf2] at hlt
    norm_num at hlt
  have hafour : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by
    have hle : a ≤ 2 := le_trans (le_abs_self a) habs
    have hge : -2 ≤ a := by
      have hna : -a ≤ |a| := neg_le_abs a
      linarith
    omega
  refine ⟨htheta, ?_⟩
  rw [htheta]
  rcases hafour with rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (2 * Real.pi / 3 + 3 * Real.pi / 2 : ℝ) = Real.pi / 6 + (1 : ℤ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_int_mul_two_pi]
    norm_num [Real.sin_pi_div_six]
  · rw [show (-(2 * Real.pi / 3) + 3 * Real.pi / 2 : ℝ) = 5 * Real.pi / 6 by ring]
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    norm_num
  · rw [show (2 * (2 * Real.pi / 3) + 3 * Real.pi / 2 : ℝ) = 5 * Real.pi / 6 + (1 : ℤ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_int_mul_two_pi]
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    norm_num
  · rw [show (-(2 * (2 * Real.pi / 3)) + 3 * Real.pi / 2 : ℝ) = Real.pi / 6 by ring]
    rw [Real.sin_pi_div_six]
    norm_num
