import Mathlib.Tactic

/-
  2026 上海卷 第2题（原卷完整结论）
  数列 {a_n} 为等比数列，a₁ = 2, a₂ = 6，求 a₄。答案 54。
  公比 q = a₂/a₁ = 3，故 a₄ = a₁ q³ = 2 × 27 = 54。
-/
example (a : ℕ → ℝ) (q : ℝ)
    (hgeo : ∀ n, a (n+1) = q * a n)
    (h1 : a 1 = 2) (h2 : a 2 = 6) : a 4 = 54 := by
  have hq : q = 3 := by
    have h := hgeo 1
    rw [h1, h2] at h
    linarith
  have h3 : a 3 = 18 := by
    have h := hgeo 2
    rw [h2, hq] at h
    norm_num at h ⊢
    exact h
  have h4 : a 4 = 54 := by
    have h := hgeo 3
    rw [h3, hq] at h
    norm_num at h ⊢
    exact h
  exact h4
