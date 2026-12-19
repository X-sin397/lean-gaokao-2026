import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-
  2026 新高考 I 卷 第3题（原卷核对）
  A = {sin(7π/6), cos(5π/3), tan(5π/4)} = {-1/2, 1/2, 1}
  B = {-√3/2, -1/2, 1}
  A ∩ B = {-1/2, 1}，答案 C。
-/
private lemma hsin : Real.sin (7 * Real.pi / 6) = -(1 : ℝ) / 2 := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring]
  rw [Real.sin_add_pi, Real.sin_pi_div_six]
  norm_num

private lemma hcos : Real.cos (5 * Real.pi / 3) = (1 : ℝ) / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring]
  rw [Real.cos_two_pi_sub, Real.cos_pi_div_three]

private lemma htan : Real.tan (5 * Real.pi / 4) = (1 : ℝ) := by
  rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring]
  rw [Real.tan_add_pi, Real.tan_pi_div_four]

private lemma hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

noncomputable def A3 : Set ℝ := {Real.sin (7 * Real.pi / 6), Real.cos (5 * Real.pi / 3), Real.tan (5 * Real.pi / 4)}
noncomputable def B3 : Set ℝ := {-Real.sqrt 3 / 2, -(1 : ℝ) / 2, 1}

example : A3 ∩ B3 = ({-(1 : ℝ) / 2, 1} : Set ℝ) := by
  ext x
  constructor
  · intro h
    have ha : x = -(1 : ℝ) / 2 ∨ x = (1 : ℝ) / 2 ∨ x = 1 := by
      simpa [A3, hsin, hcos, htan] using h.1
    have hb : x = -Real.sqrt 3 / 2 ∨ x = -(1 : ℝ) / 2 ∨ x = 1 := by
      simpa [B3] using h.2
    rcases ha with rfl | rfl | rfl
    · simp
    · rcases hb with hb | hb | hb
      · exfalso
        nlinarith [hsqrt3_pos]
      · norm_num at hb
      · norm_num at hb
    · simp
  · intro h
    have ha : x = -(1 : ℝ) / 2 ∨ x = 1 := by simpa using h
    rcases ha with rfl | rfl
    · constructor
      · simp [A3, hsin, hcos, htan]
      · simp [B3]
    · constructor
      · simp [A3, hsin, hcos, htan]
      · simp [B3]
