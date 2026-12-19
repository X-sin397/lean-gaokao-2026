import Mathlib.Tactic

/-
  2026 天津卷 第7题（原卷答案 B）
  (x+1/x)(x+4/x) = x^2 + 5 + 4/x^2 ≥ 9，
  等号当 x^2=2 即 x=±√2 时取得，故最小值为 9。
-/
example : (∀ x : ℝ, x ≠ 0 → 9 ≤ (x + 1/x)*(x + 4/x)) ∧
    (∃ x : ℝ, x ≠ 0 ∧ (x + 1/x)*(x + 4/x) = 9) := by
  constructor
  · intro x hx
    have hx2 : 0 < x^2 := sq_pos_of_ne_zero hx
    rw [show (x + 1/x)*(x + 4/x) = (x^2+1)*(x^2+4)/x^2 by field_simp [hx]]
    rw [le_div_iff₀ hx2]
    nlinarith [sq_nonneg (x^2 - 2)]
  · refine ⟨Real.sqrt 2, ?_, ?_⟩
    · exact ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    · have hs : (Real.sqrt 2)^2 = (2 : ℝ) := by norm_num [Real.sq_sqrt]
      have hsne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
      field_simp [hsne]
      nlinarith
