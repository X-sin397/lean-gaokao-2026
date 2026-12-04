import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option maxHeartbeats 800000

/-
  2026 北京卷 第16题（原卷完整结论）
  f(x)=2sinωx cosφ+2cosωx sinφ = 2sin(ωx+φ)。
  最小正周期 π，f(0)>0，f(π/4)=1，|φ|<π/2
  ⟹ ω=2，φ=π/3；单调递减区间 [π/12+kπ, 7π/12+kπ] (k∈ℤ)。
-/

example (w : ℝ) (hw : 0 < w) (hper : 2 * Real.pi / w = Real.pi) : w = 2 := by
  field_simp at hper
  nlinarith [Real.pi_pos]

example (φ : ℝ) (hneg : -(Real.pi / 2) < φ) (hpos : φ < Real.pi / 2)
    (hf0 : 2 * Real.sin φ > 0) (hfq : 2 * Real.sin (2 * (Real.pi / 4) + φ) = 1) :
    φ = Real.pi / 3 := by
  have hsin : 0 < Real.sin φ := by linarith
  have hφge0 : 0 ≤ φ := by
    by_contra hn
    have hφlt : φ < 0 := lt_of_not_ge hn
    have hnegpos : 0 < -φ := by linarith
    have hneglt : -φ < Real.pi := by linarith [Real.pi_pos]
    have hsneg : 0 < Real.sin (-φ) := Real.sin_pos_of_pos_of_lt_pi hnegpos hneglt
    rw [Real.sin_neg] at hsneg
    linarith
  have hcos : Real.cos φ = 1 / 2 := by
    have hs : 2 * (Real.pi / 4) + φ = φ + Real.pi / 2 := by ring
    rw [hs, Real.sin_add_pi_div_two] at hfq
    linarith
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨hφge0, by linarith [Real.pi_pos]⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · rw [hcos, Real.cos_pi_div_three]

noncomputable def f16 (x : ℝ) : ℝ := 2 * Real.sin (x * 2 + Real.pi / 3)

lemma f16_hasDerivAt (x : ℝ) : HasDerivAt f16 (4 * Real.cos (2 * x + Real.pi / 3)) x := by
  have hlin1 : HasDerivAt (fun y : ℝ => y * 2) 2 x := by
    simpa using (hasDerivAt_id x).mul_const (2 : ℝ)
  have hlin : HasDerivAt (fun y : ℝ => y * 2 + Real.pi / 3) 2 x := by
    simpa using hlin1.add_const (Real.pi / 3)
  have hsin := (Real.hasDerivAt_sin (x * 2 + Real.pi / 3)).comp x hlin
  unfold f16
  convert hsin.const_mul 2 using 1
  · ext y
    simp
  · ring

example (k : ℤ) : StrictAntiOn f16
    (Set.Icc (Real.pi / 12 + (k : ℝ) * Real.pi) (7 * Real.pi / 12 + (k : ℝ) * Real.pi)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold f16
    fun_prop
  · intro x hxint
    have hx : x ∈ Set.Ioo (Real.pi / 12 + (k : ℝ) * Real.pi)
        (7 * Real.pi / 12 + (k : ℝ) * Real.pi) := by
      simpa only [interior_Icc] using hxint
    rw [(f16_hasDerivAt x).deriv]
    let u : ℝ := 2 * x + Real.pi / 3 - (k : ℝ) * (2 * Real.pi)
    have hu_gt : Real.pi / 2 < u := by
      dsimp [u]
      nlinarith [hx.1, Real.pi_pos]
    have hu_lt : u < Real.pi + Real.pi / 2 := by
      dsimp [u]
      nlinarith [hx.2, Real.pi_pos]
    have hcosu : Real.cos u < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hu_gt hu_lt
    have hper : Real.cos (2 * x + Real.pi / 3) = Real.cos u := by
      rw [show 2 * x + Real.pi / 3 = u + (k : ℝ) * (2 * Real.pi) by dsimp [u]; ring]
      exact Real.cos_add_int_mul_two_pi u k
    rw [hper]
    nlinarith
