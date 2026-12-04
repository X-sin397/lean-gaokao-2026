import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-
  2026 北京卷 第8题（原卷完整结论）
  f(x)=sin(x+φ)，0<φ<2π。向右平移 3φ 后与 f 关于 x 轴对称，
  求 φ 的取值个数为 3，答案 C；精确解集为 {π/3, π, 5π/3}。
-/
private def Sol8 (φ : ℝ) : Prop :=
  0 < φ ∧ φ < 2 * Real.pi ∧ Real.sin (-2 * φ) = - Real.sin φ

example : {φ : ℝ | Sol8 φ} = {Real.pi / 3, Real.pi, 5 * Real.pi / 3} := by
  ext φ
  constructor
  · intro h
    rcases h with ⟨hφ0, hφ2, hsin⟩
    have hsum : Real.sin (-2 * φ) + Real.sin φ = 0 := by linarith
    rw [Real.sin_add_sin] at hsum
    have hmul : 2 * Real.sin ((-2 * φ + φ) / 2) * Real.cos ((-2 * φ - φ) / 2) = 0 := hsum
    rcases mul_eq_zero.mp hmul with hleft | hcoszero
    · have hsinzero : Real.sin ((-2 * φ + φ) / 2) = 0 := by
        rcases mul_eq_zero.mp hleft with htwo | hs
        · norm_num at htwo
        · exact hs
      rcases Real.sin_eq_zero_iff.mp hsinzero with ⟨n, hn⟩
      have hnR : (n : ℝ) * Real.pi = (-2 * φ + φ) / 2 := hn
      have hnegR : (n : ℝ) < 0 := by
        have : (n : ℝ) * Real.pi < 0 := by nlinarith [hφ0, Real.pi_pos]
        nlinarith [Real.pi_pos]
      have hgtR : -1 < (n : ℝ) := by
        have : -Real.pi < (n : ℝ) * Real.pi := by nlinarith [hφ2, Real.pi_pos]
        nlinarith [Real.pi_pos]
      have hnneg : n < 0 := by exact_mod_cast hnegR
      have hngt : -1 < n := by exact_mod_cast hgtR
      have : False := by omega
      exact this.elim
    · have harg : (-2 * φ - φ) / 2 = -(3 * φ / 2) := by ring
      rw [harg, Real.cos_neg] at hcoszero
      have hcoszero' : Real.cos (3 * φ / 2) = 0 := hcoszero
      rcases Real.cos_eq_zero_iff.mp hcoszero' with ⟨k, hk⟩
      have hposOddR : (0 : ℝ) < 2 * (k : ℝ) + 1 := by
        have : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by nlinarith [hk, hφ0, Real.pi_pos]
        nlinarith [Real.pi_pos]
      have hltOddR : 2 * (k : ℝ) + 1 < 6 := by
        nlinarith [hk, hφ2, Real.pi_pos]
      have hposOddZ : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast hposOddR
      have hltOddZ : 2 * k + 1 < 6 := by exact_mod_cast hltOddR
      have hkcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hkcases with rfl | rfl | rfl
      · left
        norm_num at hk
        nlinarith [hk, Real.pi_pos]
      · right; left
        norm_num at hk
        nlinarith [hk, Real.pi_pos]
      · right; right
        norm_num at hk
        rw [← hk]
        simp
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · constructor
      · positivity
      · constructor
        · nlinarith [Real.pi_pos]
        · rw [show -2 * (Real.pi / 3) = -(2 * Real.pi / 3) by ring, Real.sin_neg]
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    · constructor
      · positivity
      · constructor
        · nlinarith [Real.pi_pos]
        · rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, Real.sin_pi]
    · constructor
      · positivity
      · constructor
        · nlinarith [Real.pi_pos]
        · rw [show -2 * (5 * Real.pi / 3) = -(10 * Real.pi / 3) by ring, Real.sin_neg]
          rw [show 10 * Real.pi / 3 = 4 * Real.pi / 3 + 2 * Real.pi by ring, Real.sin_add_two_pi]
          rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.sin_pi, Real.cos_pi]
          norm_num
          rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub]
          rw [Real.sin_pi_div_three]
          ring
