import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 19 题（解答题，17 分，压轴）
  已知函数 f(x) = x·e^x + a·x + b，曲线 y=f(x) 在点 (0, f(0)) 处的切线方程为 y = -2x + 1。
  (1) 求 a, b；
  (2) 当 x>0 时，f(x+m) - f(x) > m，求 m 的取值范围；
  (3) 当 x>0 时，f(k+x) + f(k-x) > 2f(k)，求 k 的最小值。

  答案：(1) a=-3, b=1；(2) m ∈ [ln4, +∞)；(3) k_min = -2。

  本文件端到端形式化全部三问，无未完成证明、无公理、无承认式占位。
-/

noncomputable section

-- ==================== 公共定义与导数 ====================

/-- 含参函数 f(x) = x·e^x + a·x + b -/
def q19_f (a b x : ℝ) : ℝ := x * Real.exp x + a * x + b

/-- f'(x) = (x+1)e^x + a -/
lemma q19_f_hasDerivAt (a b x : ℝ) :
    HasDerivAt (q19_f a b) ((x + 1) * Real.exp x + a) x := by
  have h1 : HasDerivAt (id * Real.exp) (1 * Real.exp x + x * Real.exp x) x := by
    simpa using (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
  have h2 : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have h3 : HasDerivAt (fun _y : ℝ => b) 0 x := hasDerivAt_const x b
  have h := (h1.add h2).add h3
  convert h using 1
  · ext y
    simp [q19_f, Pi.add_apply, Pi.mul_apply]
  · ring

/-- 确定参数后的函数 f(x) = x·e^x - 3x + 1 -/
def q19_F (x : ℝ) : ℝ := q19_f (-3) 1 x

lemma q19_F_hasDerivAt (x : ℝ) :
    HasDerivAt q19_F ((x + 1) * Real.exp x - 3) x := by
  exact q19_f_hasDerivAt (-3) 1 x

/-- g(x) = f(x) - x = x·e^x - 4x + 1 -/
def q19_g (x : ℝ) : ℝ := x * Real.exp x - 4 * x + 1

lemma q19_g_hasDerivAt (x : ℝ) :
    HasDerivAt q19_g ((x + 1) * Real.exp x - 4) x := by
  have h1 : HasDerivAt (id * Real.exp) (1 * Real.exp x + x * Real.exp x) x := by
    simpa using (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
  have h2 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
    simpa using (hasDerivAt_id x).const_mul 4
  have h3 : HasDerivAt (fun _y : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
  have h := (h1.sub h2).add h3
  convert h using 1
  · ext y
    simp [q19_g, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  · ring

lemma q19_g_deriv (x : ℝ) : deriv q19_g x = (x + 1) * Real.exp x - 4 :=
  (q19_g_hasDerivAt x).deriv

-- ==================== 第 (1) 问 ====================

/-- 切线 y=-2x+1 在 (0,f(0))：f(0)=1 且 f'(0)=-2，故 a=-3, b=1。 -/
theorem q19_part1 (a b : ℝ)
    (hp : q19_f a b 0 = 1)
    (hd : HasDerivAt (q19_f a b) (-2) 0) :
    a = -3 ∧ b = 1 := by
  have hcalc := q19_f_hasDerivAt a b 0
  have huniq : (0 + 1 : ℝ) * Real.exp 0 + a = -2 := hcalc.unique hd
  constructor
  · norm_num at huniq ⊢
    linarith
  · simpa [q19_f] using hp

-- ==================== 第 (2) 问的代数准备 ====================

/-- q19_F t = q19_g t + t -/
lemma q19_F_eq_g_add (t : ℝ) : q19_F t = q19_g t + t := by
  simp [q19_F, q19_f, q19_g]
  ring

/-- 核心差分恒等式 -/
lemma q19_g_diff (x m : ℝ) :
    q19_g (x + m) - q19_g x =
      x * Real.exp x * (Real.exp m - 1) + m * (Real.exp (x + m) - 4) := by
  rw [q19_g, q19_g, Real.exp_add]
  ring

/-- g 在 [2, +∞) 上严格递增 -/
lemma q19_g_strictMonoOn_Ici2 : StrictMonoOn q19_g (Set.Ici (2 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (2 : ℝ))
  · have hc : Continuous q19_g := by
      unfold q19_g
      fun_prop
    exact hc.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [q19_g_deriv]
    have hx2 : (2 : ℝ) < x := hx
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      norm_num at h ⊢
      exact h
    have hexp2x : Real.exp 2 < Real.exp x := (Real.exp_lt_exp).mpr hx2
    have he3 : (3 : ℝ) < Real.exp x := lt_of_le_of_lt he2 hexp2x
    have hx1 : (3 : ℝ) < x + 1 := by linarith
    nlinarith [Real.exp_pos x]

-- ==================== 第 (2) 问：充分性 m ≥ ln4 ====================

/-- 若 m ≥ ln4，则对一切 x>0 有 f(x+m)-f(x) > m -/
theorem q19_part2_sufficient {m : ℝ} (hm : Real.log 4 ≤ m) :
    ∀ x > 0, q19_F (x + m) - q19_F x > m := by
  intro x hx
  have hFg1 := q19_F_eq_g_add (x + m)
  have hFg2 := q19_F_eq_g_add x
  rw [hFg1, hFg2]
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.log_pos (by norm_num)) hm
  have h4le : (4 : ℝ) ≤ Real.exp m := (Real.log_le_iff_le_exp (by norm_num)).mp hm
  have h1ltE : (1 : ℝ) < Real.exp m := lt_of_lt_of_le (by norm_num) h4le
  have hEpos : 0 < Real.exp m := Real.exp_pos m
  have hxpos : 0 < Real.exp x := Real.exp_pos x
  have hx1 : (1 : ℝ) < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hexm : Real.exp (x + m) = Real.exp x * Real.exp m := Real.exp_add x m
  have hexm_gt4 : (4 : ℝ) < Real.exp (x + m) := by
    rw [hexm]
    nlinarith
  have hterm1 : 0 < x * Real.exp x * (Real.exp m - 1) := by positivity
  have hterm2 : 0 < m * (Real.exp (x + m) - 4) := mul_pos hm_pos (by linarith)
  have hdiff : q19_g (x + m) - q19_g x > 0 := by
    rw [q19_g_diff]
    linarith
  linarith

-- ==================== 第 (2) 问：必要性 m < ln4 时构造反例 ====================

/-- m = 0 时严格不等式不成立 -/
theorem q19_part2_zero_counter :
    ¬ ∀ x > 0, q19_F (x + (0 : ℝ)) - q19_F x > (0 : ℝ) := by
  intro h
  have h1 := h 1 (by norm_num)
  norm_num at h1

/-- m < 0 时取 x = 2-m，利用 g 在 [2,∞) 严格递增得反例 -/
theorem q19_part2_neg_counter {m : ℝ} (hm : m < 0) :
    ∃ x > 0, ¬ q19_F (x + m) - q19_F x > m := by
  refine ⟨2 - m, by linarith, ?_⟩
  have h2mem : (2 : ℝ) ∈ Set.Ici 2 := by simp
  have h2mmem : (2 - m) ∈ Set.Ici 2 := by simp; linarith
  have hlt : q19_g 2 < q19_g (2 - m) :=
    q19_g_strictMonoOn_Ici2 h2mem h2mmem (by linarith)
  have hsum : (2 - m) + m = (2 : ℝ) := by ring
  have hFg1 := q19_F_eq_g_add ((2 - m) + m)
  have hFg2 := q19_F_eq_g_add (2 - m)
  rw [hsum] at hFg1 ⊢
  rw [hFg1, hFg2]
  intro hcontra
  linarith

/-- 0 < m < ln4 时取 x = A/(2B)，用 e^{-x} ≥ 1-x 得反例 -/
theorem q19_part2_small_pos_counter {m : ℝ} (hm_pos : 0 < m) (hm_lt : m < Real.log 4) :
    ∃ x > 0, ¬ q19_F (x + m) - q19_F x > m := by
  let A : ℝ := m * (4 - Real.exp m)
  let E : ℝ := Real.exp m
  let B : ℝ := E - 1 + 4 * m
  let x : ℝ := A / (2 * B)
  have hEpos : 0 < E := Real.exp_pos m
  have hE_lt4 : E < 4 := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mp hm_lt
  have hE_gt1 : (1 : ℝ) < E := (Real.one_lt_exp_iff).mpr hm_pos
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; nlinarith
  have hEm_pos : 0 < E * m := mul_pos hEpos hm_pos
  have hB_gt_A : A < B := by
    dsimp [A, B]
    nlinarith
  have hA_lt_2B : A < 2 * B := by linarith
  have h2B_pos : 0 < 2 * B := by positivity
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_lt_one : x < 1 := by
    dsimp [x]
    exact (div_lt_one h2B_pos).mpr hA_lt_2B
  have h1mx_pos : 0 < 1 - x := by linarith
  have h_ex_neg : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h_le : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hmul_le : (1 - x) * Real.exp x ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_right h_le (le_of_lt (Real.exp_pos x))
    rw [h_ex_neg] at h'
    exact h'
  have hex_le : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ h1mx_pos]
    nlinarith [hmul_le]
  let C : ℝ := x * (E - 1) + m * E
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hdiff_eq : q19_g (x + m) - q19_g x = Real.exp x * C - 4 * m := by
    rw [q19_g_diff]
    dsimp [C, E]
    rw [Real.exp_add]
    ring
  have hCdiv_le : Real.exp x * C ≤ C / (1 - x) := by
    calc
      Real.exp x * C ≤ (1 / (1 - x)) * C :=
        mul_le_mul_of_nonneg_right hex_le (le_of_lt hC_pos)
      _ = C / (1 - x) := by ring
  have hCdiv_identity : C / (1 - x) - 4 * m = (B * x - A) / (1 - x) := by
    dsimp [C, B, A, E]
    field_simp [ne_of_gt h1mx_pos]
    ring
  have hBx_sub_A : B * x - A = -A / 2 := by
    dsimp [x]
    field_simp [ne_of_gt hB_pos]
    ring
  have hneg : (B * x - A) / (1 - x) < 0 := by
    rw [hBx_sub_A]
    have hnegA : -A / 2 < 0 := by linarith
    exact div_neg_of_neg_of_pos hnegA h1mx_pos
  have hdiff_neg : q19_g (x + m) - q19_g x < 0 := by
    rw [hdiff_eq]
    linarith
  refine ⟨x, hx_pos, ?_⟩
  have hFg1 := q19_F_eq_g_add (x + m)
  have hFg2 := q19_F_eq_g_add x
  rw [hFg1, hFg2]
  intro hcontra
  linarith

-- ==================== 第 (3) 问 ====================

/-- f'(t) = (t+1)e^t - 3 -/
def q19_Fp (t : ℝ) : ℝ := (t + 1) * Real.exp t - 3

/-- f''(t) = (t+2)e^t -/
def q19_Fpp (t : ℝ) : ℝ := (t + 2) * Real.exp t

lemma q19_Fp_hasDerivAt (t : ℝ) : HasDerivAt q19_Fp (q19_Fpp t) t := by
  have hlin : HasDerivAt (fun y : ℝ => y + 1) 1 t := by
    have h := (hasDerivAt_id t).add (hasDerivAt_const t (1 : ℝ))
    convert h using 1
    · ext y
      simp [Pi.add_apply]
    · ring
  have h1 : HasDerivAt (fun y : ℝ => (y + 1) * Real.exp y)
      (1 * Real.exp t + (t + 1) * Real.exp t) t := by
    have h := hlin.mul (Real.hasDerivAt_exp t)
    convert h using 1
  have h2 : HasDerivAt (fun _y : ℝ => (3 : ℝ)) 0 t := hasDerivAt_const t (3 : ℝ)
  have h := h1.sub h2
  convert h using 1
  · ext y
    simp [q19_Fp, Pi.sub_apply]
  · dsimp [q19_Fpp]
    ring

lemma q19_Fp_deriv (t : ℝ) : deriv q19_Fp t = q19_Fpp t :=
  (q19_Fp_hasDerivAt t).deriv

/-- Φ_k(x) = f(k+x) + f(k-x) - 2f(k) -/
def q19_Phi (k x : ℝ) : ℝ := q19_F (k + x) + q19_F (k - x) - 2 * q19_F k

lemma q19_Phi_hasDerivAt (k x : ℝ) :
    HasDerivAt (q19_Phi k) (q19_Fp (k + x) - q19_Fp (k - x)) x := by
  have hg1 : HasDerivAt (fun y : ℝ => k + y) 1 x := by
    have h := (hasDerivAt_const x k).add (hasDerivAt_id x)
    convert h using 1
    · ext y
      simp [Pi.add_apply]
    · ring
  have h1 := (q19_F_hasDerivAt (k + x)).comp x hg1
  have h1' : HasDerivAt (fun y : ℝ => q19_F (k + y)) (q19_Fp (k + x)) x := by
    convert h1 using 1
    · ext y
      simp [Function.comp_apply]
    · dsimp [q19_Fp]
      ring
  have hg2 : HasDerivAt (fun y : ℝ => k - y) (-1) x := by
    have h := (hasDerivAt_const x k).sub (hasDerivAt_id x)
    convert h using 1
    · ext y
      simp [Pi.sub_apply]
    · ring
  have h2 := (q19_F_hasDerivAt (k - x)).comp x hg2
  have h2' : HasDerivAt (fun y : ℝ => q19_F (k - y)) (-q19_Fp (k - x)) x := by
    convert h2 using 1
    · ext y
      simp [Function.comp_apply]
    · dsimp [q19_Fp]
      ring
  have h3 : HasDerivAt (fun _y : ℝ => 2 * q19_F k) 0 x := hasDerivAt_const x (2 * q19_F k)
  have h := (h1'.add h2').sub h3
  convert h using 1
  · ext y
    simp [q19_Phi, Pi.add_apply, Pi.sub_apply]
  · ring

lemma q19_Phi_deriv (k x : ℝ) :
    deriv (q19_Phi k) x = q19_Fp (k + x) - q19_Fp (k - x) :=
  (q19_Phi_hasDerivAt k x).deriv

/-- Ψ_k(x) = f'(k+x) - f'(k-x)，其导数为 f''(k+x)+f''(k-x) -/
lemma q19_Psi_hasDerivAt (k x : ℝ) :
    HasDerivAt (fun y : ℝ => q19_Fp (k + y) - q19_Fp (k - y))
      (q19_Fpp (k + x) + q19_Fpp (k - x)) x := by
  have hg1 : HasDerivAt (fun y : ℝ => k + y) 1 x := by
    have h := (hasDerivAt_const x k).add (hasDerivAt_id x)
    convert h using 1
    · ext y
      simp [Pi.add_apply]
    · ring
  have h1 := (q19_Fp_hasDerivAt (k + x)).comp x hg1
  have h1' : HasDerivAt (fun y : ℝ => q19_Fp (k + y)) (q19_Fpp (k + x)) x := by
    convert h1 using 1
    · ext y
      simp [Function.comp_apply]
    · ring
  have hg2 : HasDerivAt (fun y : ℝ => k - y) (-1) x := by
    have h := (hasDerivAt_const x k).sub (hasDerivAt_id x)
    convert h using 1
    · ext y
      simp [Pi.sub_apply]
    · ring
  have h2 := (q19_Fp_hasDerivAt (k - x)).comp x hg2
  have h2' : HasDerivAt (fun y : ℝ => q19_Fp (k - y)) (-q19_Fpp (k - x)) x := by
    convert h2 using 1
    · ext y
      simp [Function.comp_apply]
    · ring
  have h := h1'.sub h2'
  convert h using 1
  ring

lemma q19_Psi_deriv (k x : ℝ) :
    deriv (fun y : ℝ => q19_Fp (k + y) - q19_Fp (k - y)) x =
      q19_Fpp (k + x) + q19_Fpp (k - x) :=
  (q19_Psi_hasDerivAt k x).deriv

/-- f''(k+x)+f''(k-x) 的展开式 -/
lemma q19_Fpp_sum (k x : ℝ) :
    q19_Fpp (k + x) + q19_Fpp (k - x) =
      Real.exp k * ((k + 2) * (Real.exp x + Real.exp (-x)) +
        x * (Real.exp x - Real.exp (-x))) := by
  have h1 : Real.exp (k + x) = Real.exp k * Real.exp x := Real.exp_add k x
  have h2 : Real.exp (k - x) = Real.exp k * Real.exp (-x) := by
    rw [show k - x = k + (-x) by ring, Real.exp_add]
  dsimp [q19_Fpp]
  rw [h1, h2]
  ring

/-- k ≥ -2, x > 0 时 f''(k+x)+f''(k-x) > 0 -/
lemma q19_Fpp_sum_pos {k x : ℝ} (hk : -2 ≤ k) (hx : 0 < x) :
    0 < q19_Fpp (k + x) + q19_Fpp (k - x) := by
  rw [q19_Fpp_sum]
  have hk2 : 0 ≤ k + 2 := by linarith
  have hex_pos : 0 < Real.exp x := Real.exp_pos x
  have hexneg_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hsum_pos : 0 < Real.exp x + Real.exp (-x) := by positivity
  have hlt : Real.exp (-x) < Real.exp x := (Real.exp_lt_exp).mpr (by linarith)
  have hxterm : 0 < x * (Real.exp x - Real.exp (-x)) := mul_pos hx (by linarith)
  have hterm1 : 0 ≤ (k + 2) * (Real.exp x + Real.exp (-x)) :=
    mul_nonneg hk2 (le_of_lt hsum_pos)
  have hbr : 0 < (k + 2) * (Real.exp x + Real.exp (-x)) +
      x * (Real.exp x - Real.exp (-x)) := by linarith
  exact mul_pos (Real.exp_pos k) hbr

/-- k ≥ -2 时 Ψ_k 在 [0,∞) 严格递增 -/
lemma q19_Psi_strictMonoOn {k : ℝ} (hk : -2 ≤ k) :
    StrictMonoOn (fun y : ℝ => q19_Fp (k + y) - q19_Fp (k - y)) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
  · have hc : Continuous (fun y : ℝ => q19_Fp (k + y) - q19_Fp (k - y)) := by
      unfold q19_Fp
      fun_prop
    exact hc.continuousOn
  · intro y hy
    rw [interior_Ici] at hy
    rw [q19_Psi_deriv]
    exact q19_Fpp_sum_pos hk hy

/-- f' 在 (-∞,-2] 上严格递减 -/
lemma q19_Fp_strictAntiOn_Iic_neg2 : StrictAntiOn q19_Fp (Set.Iic (-2 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic (-2 : ℝ))
  · have hc : Continuous q19_Fp := by
      unfold q19_Fp
      fun_prop
    exact hc.continuousOn
  · intro y hy
    rw [interior_Iic] at hy
    change y < -2 at hy
    rw [q19_Fp_deriv]
    dsimp [q19_Fpp]
    have hneg : y + 2 < 0 := by linarith
    exact mul_neg_of_neg_of_pos hneg (Real.exp_pos y)


-- ==================== 第 (3) 问：充分性 k ≥ -2 ====================

/-- k ≥ -2 时 Φ_k(x) > 0 对一切 x>0 成立 -/
theorem q19_part3_sufficient (k : ℝ) (hk : -2 ≤ k) :
    ∀ x > 0, q19_F (k + x) + q19_F (k - x) > 2 * q19_F k := by
  have hmono' := q19_Psi_strictMonoOn hk
  have h0mem : (0 : ℝ) ∈ Set.Ici 0 := by simp
  have hmono : StrictMonoOn (q19_Phi k) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    · have hc : Continuous (q19_Phi k) := by
        unfold q19_Phi q19_F q19_f
        fun_prop
      exact hc.continuousOn
    · intro y hy
      rw [interior_Ici] at hy
      change 0 < y at hy
      rw [q19_Phi_deriv]
      have hlt := hmono' h0mem (le_of_lt hy) hy
      simpa using hlt
  intro x hx
  have hxmem : x ∈ Set.Ici 0 := le_of_lt hx
  have hlt := hmono h0mem hxmem hx
  simp [q19_Phi] at hlt ⊢
  linarith

-- ==================== 第 (3) 问：必要性 k < -2 不成立 ====================

/-- k+h < -2 时，对 0<y≤h 有 f'(k+y)-f'(k-y)<0 -/
lemma q19_Phi'_neg_on {k h : ℝ} (hh_pos : 0 < h) (hkh : k + h < -2) :
    ∀ y, 0 < y → y ≤ h → q19_Fp (k + y) - q19_Fp (k - y) < 0 := by
  intro y hy hyh
  have hky : k + y < -2 := by linarith
  have hkmy : k - y < -2 := by linarith
  have hky_mem : k + y ∈ Set.Iic (-2) := le_of_lt hky
  have hkmy_mem : k - y ∈ Set.Iic (-2) := le_of_lt hkmy
  have horder : k - y < k + y := by linarith
  have hfp : q19_Fp (k + y) < q19_Fp (k - y) :=
    q19_Fp_strictAntiOn_Iic_neg2 hkmy_mem hky_mem horder
  linarith

/-- k < -2 时取 h=(-2-k)/2，Φ_k(h)<0，故原不等式不成立 -/
theorem q19_part3_necessary {k : ℝ} (hk : k < -2) :
    ∃ x > 0, ¬ q19_F (k + x) + q19_F (k - x) > 2 * q19_F k := by
  let h : ℝ := (-2 - k) / 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hkh : k + h < -2 := by dsimp [h]; linarith
  refine ⟨h, hh_pos, ?_⟩
  have hanti : StrictAntiOn (q19_Phi k) (Set.Icc 0 h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) h)
    · have hc : Continuous (q19_Phi k) := by
        unfold q19_Phi q19_F q19_f
        fun_prop
      exact hc.continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      change 0 < y ∧ y < h at hy
      rw [q19_Phi_deriv]
      exact q19_Phi'_neg_on hh_pos hkh y hy.1 (le_of_lt hy.2)
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 h := by simp [le_of_lt hh_pos]
  have hhmem : h ∈ Set.Icc 0 h := by simp [le_of_lt hh_pos]
  have hlt := hanti h0mem hhmem hh_pos
  simp [q19_Phi] at hlt
  intro hcontra
  linarith

-- ==================== 三问最终结论 ====================

/-- 第 (2) 问完整结论：m 的取值范围是 [ln4, +∞) -/
theorem q19_part2_full {m : ℝ} :
    (∀ x > 0, q19_F (x + m) - q19_F x > m) ↔ Real.log 4 ≤ m := by
  constructor
  · intro h
    by_contra hmnot
    have hm_lt : m < Real.log 4 := lt_of_not_ge hmnot
    rcases lt_trichotomy m 0 with hmneg | hmzero | hmpos
    · rcases q19_part2_neg_counter hmneg with ⟨x, hx, hbad⟩
      exact hbad (h x hx)
    · subst m
      exact q19_part2_zero_counter h
    · rcases q19_part2_small_pos_counter hmpos hm_lt with ⟨x, hx, hbad⟩
      exact hbad (h x hx)
  · exact q19_part2_sufficient

/-- 第 (3) 问完整结论：k 的最小值为 -2 -/
theorem q19_part3_min :
    IsLeast {k : ℝ | ∀ x > 0, q19_F (k + x) + q19_F (k - x) > 2 * q19_F k} (-2) := by
  constructor
  · exact q19_part3_sufficient (-2) (by norm_num)
  · intro k hk
    by_contra hnot
    have hklt : k < -2 := lt_of_not_ge hnot
    rcases q19_part3_necessary hklt with ⟨x, hx, hbad⟩
    exact hbad (hk x hx)
