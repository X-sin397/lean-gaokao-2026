import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
set_option maxHeartbeats 1200000

/-
  2026 天津卷 第20题
  f(x)=e^x-(2/3)sin x。
  (1) f(0)=1, f'(0)=1-2/3=1/3，切线 y=1+x/3。
  (2) x∈[-1/3,+∞) 时 f(x)≥1+x/3：
      令 g=f-1-x/3，g(0)=g'(0)=0，g''=e^x+(2/3)sin x>0；
      故 g' 严格递增，g' 在 [-1/3,0) 为负、在 (0,∞) 为正，
      g 在 [-1/3,0] 严格递减、在 [0,∞) 递增，最小值 g(0)=0。
      见 q20_2（整个区间端到端）。
  (3) a 的最大可能值为 1/3（不是 0）：
      a=1/3 成立：由(2) f(1/k)≥1+1/(3k)，且 (1+1/(3k))^3 ≥ 1+1/k，
      连乘裂项得 P_n ≥ (n+1)^(1/3)。见 q20_3_lower。
      a>1/3 失效：用 exp 上界、sin 下界得 f(1/k) ≤ (k/(k+1))^(1/3)(1+3/k²)，
      连乘并裂项得 P_n ≤ (n+1)^(1/3)·e^6；取 n 使 (n+1)^(a-1/3)>e^6 即矛盾。
      见 q20_3_max。
-/

noncomputable section

-- (1) 切线方程
example : HasDerivAt (fun x : ℝ => Real.exp x - (2/3 : ℝ) * Real.sin x)
    ((1:ℝ) - 2/3) 0 := by
  convert (Real.hasDerivAt_exp 0).sub ((Real.hasDerivAt_sin 0).const_mul (2/3 : ℝ)) using 1
  norm_num

example : Real.exp (0:ℝ) - (2/3 : ℝ) * Real.sin 0 = 1 := by norm_num

example : ((fun x : ℝ => Real.exp x - (2/3 : ℝ) * Real.sin x) 0) +
    ((1:ℝ) - 2/3) * (x - 0) = 1 + x/3 := by
  norm_num
  ring

def gfun (x : ℝ) : ℝ := Real.exp x - (2/3 : ℝ) * Real.sin x - 1 - x/3
def gder (x : ℝ) : ℝ := Real.exp x - (2/3 : ℝ) * Real.cos x - 1/3

lemma hasDerivAt_gfun (x : ℝ) : HasDerivAt gfun (gder x) x := by
  have h1 := ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_sin x).const_mul (2/3 : ℝ))).sub_const 1
  have h2 := h1.sub ((hasDerivAt_id x).div_const 3)
  convert h2 using 1
  · ext y
    simp [gfun]
  · simp [gder]

lemma hasDerivAt_gder (x : ℝ) : HasDerivAt gder (Real.exp x + (2/3 : ℝ) * Real.sin x) x := by
  have h1 := ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_cos x).const_mul (2/3 : ℝ))).sub_const (1/3 : ℝ)
  convert h1 using 1
  · ext y
    simp [gder]
  · ring

lemma deriv_gfun (x : ℝ) : deriv gfun x = gder x := (hasDerivAt_gfun x).deriv
lemma deriv_gder (x : ℝ) : deriv gder x = Real.exp x + (2/3 : ℝ) * Real.sin x := (hasDerivAt_gder x).deriv

lemma gder_zero : gder 0 = 0 := by norm_num [gder]
lemma gfun_zero : gfun 0 = 0 := by norm_num [gfun]

lemma gpp_pos (x : ℝ) (hx : -(1:ℝ)/3 ≤ x) : 0 < Real.exp x + (2/3 : ℝ) * Real.sin x := by
  by_cases hx0 : 0 ≤ x
  · have hsin : -(1:ℝ) ≤ Real.sin x := Real.neg_one_le_sin x
    have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    nlinarith
  · have hxle : x ≤ 0 := le_of_not_ge hx0
    have hsin : x ≤ Real.sin x := Real.le_sin hxle
    have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    nlinarith

lemma continuous_gder : Continuous gder := by
  unfold gder
  fun_prop

lemma continuous_gfun : Continuous gfun := by
  unfold gfun
  fun_prop

lemma strictMono_gder : StrictMonoOn gder (Set.Ici (-(1:ℝ)/3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact continuous_gder.continuousOn
  · intro x hx
    rw [deriv_gder]
    apply gpp_pos x
    exact le_of_lt (by simpa using hx)

lemma gder_neg_of_neg (x : ℝ) (hx1 : -(1:ℝ)/3 ≤ x) (hx2 : x < 0) : gder x < 0 := by
  have hmem0 : (0:ℝ) ∈ Set.Ici (-(1:ℝ)/3) := by norm_num
  have h := strictMono_gder hx1 hmem0 hx2
  simpa [gder_zero] using h

lemma strictAnti_gfun : StrictAntiOn gfun (Set.Icc (-(1:ℝ)/3) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact continuous_gfun.continuousOn
  · intro x hx
    rw [deriv_gfun]
    have hx' : -(1:ℝ)/3 < x ∧ x < 0 := by simpa using hx
    exact gder_neg_of_neg x (le_of_lt hx'.1) hx'.2

lemma gfun_nonneg (x : ℝ) (hx : -(1:ℝ)/3 ≤ x) : 0 ≤ gfun x := by
  by_cases h0 : 0 ≤ x
  · have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have hsin : Real.sin x ≤ x := Real.sin_le h0
    dsimp [gfun]
    nlinarith
  · have hxlt0 : x < 0 := lt_of_not_ge h0
    have hmemx : x ∈ Set.Icc (-(1:ℝ)/3) 0 := ⟨hx, le_of_lt hxlt0⟩
    have hmem0 : (0:ℝ) ∈ Set.Icc (-(1:ℝ)/3) 0 := by constructor <;> norm_num
    have hlt : gfun 0 < gfun x := strictAnti_gfun hmemx hmem0 hxlt0
    rw [gfun_zero] at hlt
    linarith

theorem q20_2 (x : ℝ) (hx : -(1:ℝ)/3 ≤ x) :
    1 + x/3 ≤ Real.exp x - (2/3 : ℝ) * Real.sin x := by
  have h := gfun_nonneg x hx
  dsimp [gfun] at h
  linarith

def f (x : ℝ) : ℝ := Real.exp x - (2/3 : ℝ) * Real.sin x
def Pn (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, f (1 / ((k+1 : ℕ) : ℝ))

lemma one_div_ge_neg_third (k : ℕ) (hk : 0 < k) : -(1:ℝ)/3 ≤ 1/(k:ℝ) := by
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < 1/(k:ℝ) := by positivity
  linarith

lemma f_one_div_pos (k : ℕ) (hk : 0 < k) : 0 < f (1/(k:ℝ)) := by
  have hx := one_div_ge_neg_third k hk
  have h : 1 + 1/(k:ℝ)/3 ≤ f (1/(k:ℝ)) := by
    simpa [f] using q20_2 (1/(k:ℝ)) hx
  have hd : 0 < 1/(k:ℝ) := by positivity
  linarith

lemma f_lower (k : ℕ) (hk : 0 < k) :
    1 + 1/(3*(k:ℝ)) ≤ f (1/(k:ℝ)) := by
  have hx := one_div_ge_neg_third k hk
  have h : 1 + 1/(k:ℝ)/3 ≤ f (1/(k:ℝ)) := by
    simpa [f] using q20_2 (1/(k:ℝ)) hx
  convert h using 1; ring

lemma cube_bound (k : ℕ) (hk : 0 < k) :
    1 + 1/(k:ℝ) ≤ (1 + 1/(3*(k:ℝ)))^3 := by
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hinv : 0 ≤ (k:ℝ)⁻¹ := by positivity
  ring_nf
  nlinarith [sq_nonneg ((k:ℝ)⁻¹), pow_nonneg hinv 3]

lemma prod_lower (n : ℕ) : ((n+1:ℕ):ℝ) ≤ (Pn n)^3 := by
  induction n with
  | zero => simp [Pn]
  | succ n ih =>
      rw [Pn, Finset.prod_range_succ]
      have hk : 0 < n+1 := by omega
      have hf3 : 1 + 1/((n+1:ℕ):ℝ) ≤ (f (1/((n+1:ℕ):ℝ)))^3 := by
        calc
          1 + 1/((n+1:ℕ):ℝ) ≤ (1 + 1/(3*((n+1:ℕ):ℝ)))^3 := cube_bound (n+1) hk
          _ ≤ (f (1/((n+1:ℕ):ℝ)))^3 := by
              apply pow_le_pow_left₀
              · positivity
              · exact f_lower (n+1) hk
      have hPnonneg : 0 ≤ Pn n := by
        unfold Pn
        apply Finset.prod_nonneg
        intro i hi
        exact le_of_lt (f_one_div_pos (i+1) (by omega))
      have hcast : ((n+2:ℕ):ℝ) = ((n+1:ℕ):ℝ) + 1 := by
        push_cast
        ring
      calc
        ((n+2:ℕ):ℝ) = ((n+1:ℕ):ℝ) * (1 + 1/((n+1:ℕ):ℝ)) := by
          rw [hcast]
          have hne : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
          field_simp [hne]
        _ ≤ (Pn n)^3 * (f (1/((n+1:ℕ):ℝ)))^3 := by
          exact mul_le_mul ih hf3 (by positivity) (by positivity)
        _ = (Pn n * f (1/((n+1:ℕ):ℝ)))^3 := by ring

lemma q20_3_lower (n : ℕ) : ((n+1:ℕ):ℝ) ^ ((1:ℝ)/3) ≤ Pn n := by
  have hcube := prod_lower n
  have hPpos : 0 < Pn n := by
    unfold Pn
    apply Finset.prod_pos
    intro i hi
    exact f_one_div_pos (i+1) (by omega)
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ ((n+1:ℕ):ℝ)) hcube (by norm_num : 0 ≤ (1:ℝ)/3)
  have hright : ((Pn n)^3 : ℝ) ^ ((3:ℝ)⁻¹) = Pn n := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (le_of_lt hPpos)]
    norm_num
  simpa [hright] using h

lemma exp_upper (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x ≤ 1 + x + x^2 := by
  have habs : |x| ≤ 1 := by simpa [abs_of_nonneg hx0] using hx1
  have h := Real.exp_bound (x:=x) habs (n:=3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, x^m / (m.factorial:ℝ)) = 1 + x + x^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  norm_num at h
  have hx3le : x^3 ≤ x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 (sq_nonneg x)]
  have hle : Real.exp x - (1+x+x^2/2) ≤ x^3 * (2/9) := by
    calc
      Real.exp x - (1+x+x^2/2) ≤ |Real.exp x - (1+x+x^2/2)| := le_abs_self _
      _ ≤ x^3 * (2/9) := by simpa [abs_of_nonneg hx0] using h
  nlinarith [sq_nonneg x]

lemma f_upper_poly (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    f x ≤ 1 + x/3 + 2*x^2 := by
  have hexp := exp_upper x hx0 hx1
  have hsin := Real.sin_ge_sub_cube hx0
  have hx3le : x^3 ≤ x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 (sq_nonneg x)]
  dsimp [f]
  nlinarith

lemma cube_comp (x : ℝ) (hx0 : 0 ≤ x) :
    (1 + x/3 + 2*x^2)^3 ≤ (1+x)*(1+3*x^2)^3 := by
  ring_nf
  nlinarith [sq_nonneg x, pow_nonneg hx0 3, pow_nonneg hx0 4,
             pow_nonneg hx0 5, pow_nonneg hx0 6, pow_nonneg hx0 7]

lemma f_upper_cubed (k : ℕ) (hk : 0 < k) :
    (f (1/(k:ℝ)))^3 ≤ (1 + 1/(k:ℝ)) * (1 + 3*(1/(k:ℝ))^2)^3 := by
  have hx0 : 0 ≤ 1/(k:ℝ) := by positivity
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hx1 : 1/(k:ℝ) ≤ 1 := by
    have hkpos : 0 < (k:ℝ) := by positivity
    field_simp [hkpos]
    exact hk1
  have hf := f_upper_poly (1/(k:ℝ)) hx0 hx1
  have hfnonneg : 0 ≤ f (1/(k:ℝ)) := le_of_lt (f_one_div_pos k hk)
  have h1 := pow_le_pow_left₀ hfnonneg hf 3
  have h2 := cube_comp (1/(k:ℝ)) hx0
  exact le_trans h1 h2

lemma sum_inv_sq_le_aux (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (1/((k+1:ℕ):ℝ)^2)) ≤ 2 - 1/(n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num
      · have hnpos : 1 ≤ n := by omega
        have ih' := ih hnpos
        rw [Finset.sum_range_succ]
        have htel : 1/((n+1:ℕ):ℝ)^2 ≤ 1/(n:ℝ) - 1/((n+1:ℕ):ℝ) := by
          have hnposR : 0 < (n:ℝ) := by exact_mod_cast hnpos
          have hn1posR : 0 < ((n+1:ℕ):ℝ) := by positivity
          field_simp [ne_of_gt hnposR, ne_of_gt hn1posR]
          have hcast : ((n+1:ℕ):ℝ) = (n:ℝ) + 1 := by
            push_cast
            ring
          rw [hcast]
          nlinarith
        nlinarith

lemma sum_inv_sq_le (n : ℕ) :
    (∑ k ∈ Finset.range n, (1/((k+1:ℕ):ℝ)^2)) ≤ 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnpos : 1 ≤ n := by omega
    have h := sum_inv_sq_le_aux n hnpos
    have hnonneg : 0 ≤ 1/(n:ℝ) := by positivity
    linarith

lemma prod_le_exp_sum3 (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + 3*(1/((k+1:ℕ):ℝ))^2))
      ≤ Real.exp (∑ k ∈ Finset.range n, 3*(1/((k+1:ℕ):ℝ))^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      have hterm : 1 + 3*(1/((n+1:ℕ):ℝ))^2 ≤ Real.exp (3*(1/((n+1:ℕ):ℝ))^2) := by
        have h := Real.add_one_le_exp (3*(1/((n+1:ℕ):ℝ))^2)
        linarith
      exact mul_le_mul ih hterm (by positivity) (by positivity)

lemma prod_one_add_three_le (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + 3*(1/((k+1:ℕ):ℝ))^2)) ≤ Real.exp 6 := by
  have h := prod_le_exp_sum3 n
  have hsum : (∑ k ∈ Finset.range n, 3*(1/((k+1:ℕ):ℝ))^2) ≤ 6 := by
    have hs := sum_inv_sq_le n
    have heq : (∑ k ∈ Finset.range n, 3*(1/((k+1:ℕ):ℝ))^2)
        = 3 * (∑ k ∈ Finset.range n, 1/((k+1:ℕ):ℝ)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [heq]
    nlinarith
  exact le_trans h (Real.exp_le_exp.mpr hsum)

lemma prod_telescoping (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + 1/((k+1:ℕ):ℝ))) = (n+1:ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have hne : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
      field_simp [hne]
      push_cast
      ring

lemma prod_f_upper (n : ℕ) :
    (Pn n)^3 ≤ ((n+1:ℕ):ℝ) * (Real.exp 6)^3 := by
  unfold Pn
  rw [← Finset.prod_pow]
  have hprod_le :
      (∏ k ∈ Finset.range n, (f (1/((k+1:ℕ):ℝ)))^3)
        ≤ ∏ k ∈ Finset.range n, ((1 + 1/((k+1:ℕ):ℝ)) * (1 + 3*(1/((k+1:ℕ):ℝ))^2)^3) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hf3nonneg : 0 ≤ (f (1/((n+1:ℕ):ℝ)))^3 :=
          pow_nonneg (le_of_lt (f_one_div_pos (n+1) (by omega))) 3
        have hboundnonneg : 0 ≤ ∏ k ∈ Finset.range n,
            ((1 + 1/((k+1:ℕ):ℝ)) * (1 + 3*(1/((k+1:ℕ):ℝ))^2)^3) := by
          positivity
        exact mul_le_mul ih (f_upper_cubed (n+1) (by omega)) hf3nonneg hboundnonneg
  calc
    (∏ k ∈ Finset.range n, (f (1/((k+1:ℕ):ℝ)))^3)
        ≤ ∏ k ∈ Finset.range n, ((1 + 1/((k+1:ℕ):ℝ)) * (1 + 3*(1/((k+1:ℕ):ℝ))^2)^3) := hprod_le
    _ = (∏ k ∈ Finset.range n, (1 + 1/((k+1:ℕ):ℝ))) *
        (∏ k ∈ Finset.range n, (1 + 3*(1/((k+1:ℕ):ℝ))^2)^3) := by rw [Finset.prod_mul_distrib]
    _ = ((n+1:ℕ):ℝ) * (∏ k ∈ Finset.range n, (1 + 3*(1/((k+1:ℕ):ℝ))^2))^3 := by
          rw [prod_telescoping, Finset.prod_pow]
    _ ≤ ((n+1:ℕ):ℝ) * (Real.exp 6)^3 := by
          apply mul_le_mul_of_nonneg_left
          · have hnonneg : 0 ≤ ∏ k ∈ Finset.range n, (1 + 3*(1/((k+1:ℕ):ℝ))^2) := by
              apply Finset.prod_nonneg
              intro k hk
              positivity
            exact pow_le_pow_left₀ hnonneg (prod_one_add_three_le n) 3
          · positivity

lemma q20_3_upper (n : ℕ) : Pn n ≤ ((n+1:ℕ):ℝ) ^ ((1:ℝ)/3) * Real.exp 6 := by
  have hcube := prod_f_upper n
  have hPpos : 0 < Pn n := by
    unfold Pn
    apply Finset.prod_pos
    intro i hi
    exact f_one_div_pos (i+1) (by omega)
  have hbasepos : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hpow : (((n+1:ℕ):ℝ)^((1:ℝ)/3))^3 = ((n+1:ℕ):ℝ) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (le_of_lt hbasepos)]
    norm_num
  have htargetcube : (((n+1:ℕ):ℝ) ^ ((1:ℝ)/3) * Real.exp 6)^3 =
      ((n+1:ℕ):ℝ) * (Real.exp 6)^3 := by
    rw [mul_pow, hpow]
  have htargetnonneg : 0 ≤ ((n+1:ℕ):ℝ) ^ ((1:ℝ)/3) * Real.exp 6 := by positivity
  by_contra hnot
  have hgt : ((n+1:ℕ):ℝ) ^ ((1:ℝ)/3) * Real.exp 6 < Pn n := lt_of_not_ge hnot
  have hcube_gt : (((n+1:ℕ):ℝ) ^ ((1:ℝ)/3) * Real.exp 6)^3 < (Pn n)^3 :=
    pow_lt_pow_left₀ hgt htargetnonneg (by norm_num : (3:ℕ) ≠ 0)
  rw [htargetcube] at hcube_gt
  linarith

theorem q20_3_max (a : ℝ) (ha : ∀ n : ℕ, 1 ≤ n → ((n+1:ℕ):ℝ)^a ≤ Pn n) :
    a ≤ (1:ℝ)/3 := by
  by_contra hnot
  have hagt : (1:ℝ)/3 < a := lt_of_not_ge hnot
  let δ := a - (1:ℝ)/3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (6/δ))
  have hmpos_nat : 0 < m := by
    have hexppos : 0 < Real.exp (6/δ) := Real.exp_pos _
    exact_mod_cast (lt_trans hexppos hm)
  have hm1pos : 0 < ((m+1:ℕ):ℝ) := by positivity
  have hlog1 : 6/δ < Real.log ((m+1:ℕ):ℝ) := by
    apply (Real.lt_log_iff_exp_lt hm1pos).mpr
    have hmle : (m:ℝ) < ((m+1:ℕ):ℝ) := by push_cast; linarith
    exact lt_trans hm hmle
  have hδlog : 6 < δ * Real.log ((m+1:ℕ):ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlog1 hδ
    have hcalc : δ * (6/δ) = 6 := by field_simp [ne_of_gt hδ]
    nlinarith
  have hfactor : Real.exp 6 < ((m+1:ℕ):ℝ)^δ := by
    rw [Real.rpow_def_of_pos hm1pos, mul_comm]
    exact Real.exp_lt_exp.mpr hδlog
  have hmul : ((m+1:ℕ):ℝ)^((1:ℝ)/3) * Real.exp 6 <
      ((m+1:ℕ):ℝ)^((1:ℝ)/3) * ((m+1:ℕ):ℝ)^δ := by
    exact mul_lt_mul_of_pos_left hfactor (by positivity)
  have hsum : ((1:ℝ)/3) + δ = a := by dsimp [δ]; ring
  have hrw : ((m+1:ℕ):ℝ)^((1:ℝ)/3) * ((m+1:ℕ):ℝ)^δ = ((m+1:ℕ):ℝ)^a := by
    rw [← Real.rpow_add hm1pos, hsum]
  rw [hrw] at hmul
  have hlt : Pn m < ((m+1:ℕ):ℝ)^a := by
    exact lt_of_le_of_lt (q20_3_upper m) hmul
  have hcontr := ha m hmpos_nat
  linarith
