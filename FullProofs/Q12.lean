import Mathlib.Tactic

/-
  2026 北京卷 第12题（原卷完整结论）
  S₆ = 6a₆ + 30 ⟹ d = -2；若 Sₙ ≤ S₅ 恒成立，则 8 ≤ a₁ ≤ 10，
  例如 a₁ = 9。
-/
private noncomputable def S (a1 d : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * a1 + ((n : ℝ) * ((n : ℝ) - 1) / 2) * d

example (a1 d : ℝ)
    (h6 : 6 * a1 + 15 * d = 6 * (a1 + 5 * d) + 30)
    (hmax : ∀ n : ℕ, S a1 d n ≤ S a1 d 5) :
    d = -2 ∧ 8 ≤ a1 ∧ a1 ≤ 10 := by
  have hd : d = -2 := by linarith
  have h4 := hmax 4
  have h6n := hmax 6
  norm_num [S] at h4 h6n
  constructor
  · exact hd
  · constructor <;> nlinarith
