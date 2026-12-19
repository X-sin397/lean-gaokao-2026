import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

noncomputable section

open Real

/-
  2026 上海卷 第11题（原卷完整结论）
  f(t)=A·sin(ωt+φ)+B (A>0, B∈R, ω>0, 0≤φ<2π) 描述质点速度。
  当 v=0 或 v=4 时导数为 0，初始速度为 0，速度首次达到 4 用时 0.1 秒。
  端到端证明参数唯一性：A=2, B=2, ω=10π, φ=3π/2，即 f(t)=−2cos(10πt)+2。
  推导链：导数为 0 定极值 → sinφ=−1、B=A → 2A=4 → A=B=2 → φ=3π/2；
  sin(ω/10+3π/2)=1 定 ω=10π(2m−1)，首次性排除 m≥2 得 m=1。
  末尾另附答案函数满足全部条件的验证。
-/

/-- 一般模型 f(t)=A·sin(ωt+φ)+B -/
def q11f (A ω φ B : ℝ) (t : ℝ) : ℝ := A * Real.sin (ω * t + φ) + B

lemma q11f_hasDerivAt (A ω φ B t : ℝ) :
    HasDerivAt (q11f A ω φ B) (A * ω * Real.cos (ω * t + φ)) t := by
  have hlin : HasDerivAt (fun t : ℝ => ω * t + φ) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const φ
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t + φ))
      (Real.cos (ω * t + φ) * ω) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * t + φ)).comp t hlin
  unfold q11f
  convert (hsin.const_mul A).add_const B using 1 <;> ring

lemma q11f_deriv (A ω φ B t : ℝ) :
    deriv (q11f A ω φ B) t = A * ω * Real.cos (ω * t + φ) :=
  (q11f_hasDerivAt A ω φ B t).deriv

/-- 参数唯一性 -/
example (A ω φ B : ℝ) (hA : 0 < A) (hω : 0 < ω) (hφ0 : 0 ≤ φ) (hφ2 : φ < 2 * π)
    (hder0 : ∀ t : ℝ, q11f A ω φ B t = 0 → deriv (q11f A ω φ B) t = 0)
    (hder4 : ∀ t : ℝ, q11f A ω φ B t = 4 → deriv (q11f A ω φ B) t = 0)
    (h0 : q11f A ω φ B 0 = 0)
    (h1 : q11f A ω φ B (1 / 10) = 4)
    (hfirst : ∀ t : ℝ, 0 < t → t < 1 / 10 → q11f A ω φ B t ≠ 4) :
    A = 2 ∧ B = 2 ∧ ω = 10 * π ∧ φ = 3 * π / 2 := by
  have hAω : 0 < A * ω := mul_pos hA hω
  have hd0 : deriv (q11f A ω φ B) 0 = A * ω * Real.cos φ := by
    simpa using q11f_deriv A ω φ B 0
  have hcos0 : Real.cos φ = 0 := by
    have h := hder0 0 h0
    rw [hd0] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hAω)
  have hsinphi : Real.sin φ = 1 ∨ Real.sin φ = -1 :=
    Real.cos_eq_zero_iff_sin_eq.mp hcos0
  have hd1 : deriv (q11f A ω φ B) (1 / 10) = A * ω * Real.cos (ω * (1 / 10) + φ) := by
    simpa using q11f_deriv A ω φ B (1 / 10)
  have hcos1 : Real.cos (ω * (1 / 10) + φ) = 0 := by
    have h := hder4 (1 / 10) h1
    rw [hd1] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hAω)
  have hsinarg : Real.sin (ω * (1 / 10) + φ) = 1 ∨ Real.sin (ω * (1 / 10) + φ) = -1 :=
    Real.cos_eq_zero_iff_sin_eq.mp hcos1
  have h0' : A * Real.sin φ + B = 0 := by simpa [q11f] using h0
  have h1' : A * Real.sin (ω * (1 / 10) + φ) + B = 4 := by
    simpa [q11f] using h1
  have hsinφ_m1 : Real.sin φ = -1 := by
    rcases hsinphi with hs | hs
    · rcases hsinarg with ht | ht
      · nlinarith
      · nlinarith
    · exact hs
  rw [hsinφ_m1] at h0'
  have hB_eq_A : B = A := by linarith
  have hsinarg1 : Real.sin (ω * (1 / 10) + φ) = 1 := by
    rcases hsinarg with ht | ht
    · exact ht
    · nlinarith [h0']
  have hAval : A = 2 := by nlinarith [h0']
  have hBval : B = 2 := by linarith
  rcases (Real.sin_eq_neg_one_iff.mp hsinφ_m1) with ⟨k, hk⟩
  have hk1 : k = 1 := by
    have hk_lo : (1 / 4 : ℝ) ≤ (k : ℝ) := by nlinarith [hφ0]
    have hk_hi : (k : ℝ) < 5 / 4 := by nlinarith [hφ2]
    have hk_pos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by nlinarith
      exact_mod_cast this
    have hk_lt2 : k < 2 := by
      have : (k : ℝ) < 2 := by nlinarith
      exact_mod_cast this
    omega
  have hφval : φ = 3 * π / 2 := by
    rw [hk1] at hk
    nlinarith [Real.pi_pos]
  rw [hAval, hBval] at h1' h0 h1 hder0 hder4 hfirst
  rw [hφval] at h1' h0 h1 hder0 hder4 hfirst
  have hsin_final : Real.sin (ω * (1 / 10) + 3 * π / 2) = 1 := by
    norm_num at h1'
    linarith
  rcases (Real.sin_eq_one_iff.mp hsin_final) with ⟨m, hm⟩
  have hm_pos : (0 : ℤ) < m := by
    have : (0 : ℝ) < (m : ℝ) := by nlinarith [hω, Real.pi_pos]
    exact_mod_cast this
  have hm_eq1 : m = 1 := by
    by_contra hne
    have hm_ge2 : (2 : ℤ) ≤ m := by omega
    have hmreal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hω_big : 10 * π < ω := by nlinarith [Real.pi_pos]
    let t0 : ℝ := π / ω
    have ht0_pos : 0 < t0 := by dsimp [t0]; positivity
    have ht0_lt : t0 < 1 / 10 := by
      dsimp [t0]
      rw [div_lt_iff₀ hω]
      nlinarith [Real.pi_pos]
    have hsin5 : Real.sin (π + 3 * π / 2) = 1 := by
      have heq : π + 3 * π / 2 = π / 2 + 2 * π := by ring
      rw [heq, Real.sin_add_two_pi, Real.sin_pi_div_two]
    have hf0 : q11f 2 ω (3 * π / 2) 2 t0 = 4 := by
      unfold q11f
      have hwt : ω * t0 = π := by
        dsimp [t0]
        field_simp [ne_of_gt hω]
      rw [hwt, hsin5]
      norm_num
    exact (hfirst t0 ht0_pos ht0_lt) hf0
  rw [hm_eq1] at hm
  have hωval : ω = 10 * π := by nlinarith [Real.pi_pos]
  exact ⟨hAval, hBval, hωval, hφval⟩

/-- 答案函数等价：q11f 2 (10π) (3π/2) 2 t = −2cos(10πt)+2。 -/
lemma q11f_answer_eq (t : ℝ) :
    q11f 2 (10 * π) (3 * π / 2) 2 t = -2 * Real.cos (10 * π * t) + 2 := by
  unfold q11f
  have hs : Real.sin (10 * π * t + 3 * π / 2) = -Real.cos (10 * π * t) := by
    rw [show 10 * π * t + 3 * π / 2 = (10 * π * t - π / 2) + 2 * π by ring_nf]
    rw [Real.sin_add_two_pi, Real.sin_sub_pi_div_two]
  rw [hs]
  ring

noncomputable def f11 (t : ℝ) : ℝ := -2 * Real.cos (10 * Real.pi * t) + 2

lemma f11_hasDerivAt (t : ℝ) :
    HasDerivAt f11 (20 * Real.pi * Real.sin (10 * Real.pi * t)) t := by
  let c : ℝ := 10 * Real.pi
  have hlin : HasDerivAt (fun t : ℝ => c * t) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hcomp : HasDerivAt (fun t : ℝ => Real.cos (c * t)) (-Real.sin (c * t) * c) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (c * t)).comp t hlin
  have hmain : HasDerivAt (fun t : ℝ => -2 * Real.cos (c * t) + 2)
      ((-2) * (-Real.sin (c * t) * c)) t := by
    simpa using (hcomp.const_mul (-2)).add_const 2
  unfold f11
  convert hmain using 1 <;> dsimp [c] <;> ring_nf

lemma f11_deriv (t : ℝ) : deriv f11 t = 20 * Real.pi * Real.sin (10 * Real.pi * t) :=
  (f11_hasDerivAt t).deriv

-- 答案验证：f(0)=0
example : f11 0 = 0 := by norm_num [f11]

-- 答案验证：f(0.1)=4
example : f11 (1 / 10) = 4 := by
  unfold f11
  have hcos : Real.cos (10 * Real.pi * (1 / 10 : ℝ)) = -1 := by
    rw [show 10 * Real.pi * (1 / 10) = Real.pi by ring]
    exact Real.cos_pi
  rw [hcos]
  norm_num

-- 答案验证："第一次"：0<t<0.1 时 f(t)<4
example (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 10) : f11 t < 4 := by
  unfold f11
  have harg0 : 0 < 10 * Real.pi * t := by positivity
  have harg1 : 10 * Real.pi * t < Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hcosgt : -1 < Real.cos (10 * Real.pi * t) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi harg0.le le_rfl harg1
    rw [Real.cos_pi] at h
    linarith
  nlinarith

-- 答案验证：f(t)=0 时导数为 0
example (t : ℝ) (h : f11 t = 0) : deriv f11 t = 0 := by
  rw [f11_deriv]
  unfold f11 at h
  have hcos : Real.cos (10 * Real.pi * t) = 1 := by linarith
  have hsin : Real.sin (10 * Real.pi * t) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (10 * Real.pi * t)
    rw [hcos] at hsq
    nlinarith [sq_nonneg (Real.sin (10 * Real.pi * t))]
  rw [hsin]
  ring

-- 答案验证：f(t)=4 时导数为 0
example (t : ℝ) (h : f11 t = 4) : deriv f11 t = 0 := by
  rw [f11_deriv]
  unfold f11 at h
  have hcos : Real.cos (10 * Real.pi * t) = -1 := by linarith
  have hsin : Real.sin (10 * Real.pi * t) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (10 * Real.pi * t)
    rw [hcos] at hsq
    nlinarith [sq_nonneg (Real.sin (10 * Real.pi * t))]
  rw [hsin]
  ring
