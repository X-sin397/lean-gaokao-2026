/-
  第16题：三角函数 —— Mathlib 严格证明
  f(x)=2sin(ωx+φ)，ω>0，|φ|<π/2，最小正周期 π，f(0)>0，f(π/4)=1
  (I) ω=2, φ=π/3; (II) 单调递减区间 [π/12+kπ, 7π/12+kπ]
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

-- 周期 π ⟹ ω=2（sin(ωx) 最小正周期 = 2π/ω，令 2π/ω=π）
example (w : ℝ) (hw : 0 < w) (hper : 2*Real.pi / w = Real.pi) : w = 2 := by
  field_simp at hper
  nlinarith [Real.pi_pos]

-- f(π/4)=1 ⟹ cos φ=1/2
example (φ : ℝ) (h : 2*Real.sin (2*(Real.pi/4) + φ) = 1) : Real.cos φ = 1/2 := by
  have hs : 2*(Real.pi/4) + φ = φ + Real.pi/2 := by ring
  rw [hs, Real.sin_add_pi_div_two] at h
  linarith

-- f(0)>0 且 |φ|<π/2 ⟹ φ≥0（反证：φ<0 ⟹ sin(-φ)>0 ⟹ sin φ<0 矛盾）
example (φ : ℝ) (hphi_neg : -(Real.pi/2) < φ) (_hphi_pos : φ < Real.pi/2)
    (hsin : 0 < Real.sin φ) : 0 ≤ φ := by
  by_contra hn
  have hφlt : φ < 0 := lt_of_not_ge hn
  have hneg_pos : 0 < -φ := by linarith
  have hneg_lt_pi : -φ < Real.pi := by linarith [Real.pi_pos]
  have hsneg : 0 < Real.sin (-φ) := Real.sin_pos_of_pos_of_lt_pi hneg_pos hneg_lt_pi
  rw [Real.sin_neg] at hsneg
  linarith

-- cos φ=1/2 且 φ∈[0,π] ⟹ φ=π/3
example (φ : ℝ) (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi)
    (hcos : Real.cos φ = 1/2) : φ = Real.pi/3 := by
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨hφ0, hφpi⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · rw [hcos, Real.cos_pi_div_three]

-- 完整链：|φ|<π/2, f(0)>0, f(π/4)=1 ⟹ φ=π/3
example (φ : ℝ) (hphi_neg : -(Real.pi/2) < φ) (_hphi_pos : φ < Real.pi/2)
    (hf0 : 2*Real.sin φ > 0) (hfq : 2*Real.sin (2*(Real.pi/4)+φ) = 1) : φ = Real.pi/3 := by
  have hsin : 0 < Real.sin φ := by linarith
  have hφge0 : 0 ≤ φ := by
    by_contra hn
    have hφlt : φ < 0 := lt_of_not_ge hn
    have hneg_pos : 0 < -φ := by linarith
    have hneg_lt_pi : -φ < Real.pi := by linarith [Real.pi_pos]
    have hsneg : 0 < Real.sin (-φ) := Real.sin_pos_of_pos_of_lt_pi hneg_pos hneg_lt_pi
    rw [Real.sin_neg] at hsneg
    linarith
  have hcos : Real.cos φ = 1/2 := by
    have hs : 2*(Real.pi/4) + φ = φ + Real.pi/2 := by ring
    rw [hs, Real.sin_add_pi_div_two] at hfq
    linarith
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨hφge0, by linarith [Real.pi_pos]⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · rw [hcos, Real.cos_pi_div_three]
