import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-
  2026 新高考 I 卷 第6题（原卷核对：f(x) = (x+2)/(e^x + a) 最大值为 1）
  在四个选项 {1/2, 1, 3/2, 2} 中只有 a = 1 成立，答案 B。
  关键：e^x ≥ x+1（Real.add_one_le_exp）。
-/
example (a : ℝ) (ha : a = (1 : ℝ) / 2 ∨ a = 1 ∨ a = (3 : ℝ) / 2 ∨ a = 2)
    (hmax : ∀ x : ℝ, (x + 2) / (Real.exp x + a) ≤ 1)
    (hatt : ∃ x : ℝ, (x + 2) / (Real.exp x + a) = 1) : a = 1 := by
  rcases ha with rfl | rfl | rfl | rfl
  · have h0 := hmax 0
    norm_num at h0
  · rfl
  · rcases hatt with ⟨x, hx⟩
    have hden : 0 < Real.exp x + (3 : ℝ) / 2 := by positivity
    have hlt : (x + 2) / (Real.exp x + (3 : ℝ) / 2) < 1 := by
      by_cases hx2 : x + 2 ≤ 0
      · have hle : (x + 2) / (Real.exp x + (3 : ℝ) / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hx2 (le_of_lt hden)
        linarith
      · rw [div_lt_iff₀ hden]
        have he : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
        linarith
    linarith
  · rcases hatt with ⟨x, hx⟩
    have hden : 0 < Real.exp x + (2 : ℝ) := by positivity
    have hlt : (x + 2) / (Real.exp x + 2) < 1 := by
      by_cases hx2 : x + 2 ≤ 0
      · have hle : (x + 2) / (Real.exp x + 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hx2 (le_of_lt hden)
        linarith
      · rw [div_lt_iff₀ hden]
        have he : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
        linarith
    linarith
