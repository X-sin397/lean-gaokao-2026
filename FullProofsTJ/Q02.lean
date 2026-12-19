import Mathlib.Tactic

/-
  2026 天津卷 第2题（原卷答案 A）
  "x > 0" 是 "x^2 + 3x > 0" 的充分而不必要条件。
  因为 x^2+3x>0 ⟺ x>0 或 x<-3，故 x>0 ⇒ 不等式成立，反之不成立（取 x=-4）。
-/
example : (∀ x : ℝ, x > 0 → x^2 + 3*x > 0) ∧ ¬ (∀ x : ℝ, x^2 + 3*x > 0 → x > 0) := by
  constructor
  · intro x hx
    have hx2 : 0 < x^2 := sq_pos_of_pos hx
    nlinarith
  · intro h
    have hx : ((-4 : ℝ)^2 + 3*(-4) > 0) := by norm_num
    have h' := h (-4) hx
    norm_num at h'
