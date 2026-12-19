import Mathlib.Tactic

/-
  2026 上海卷 第5题（原卷完整结论）
  f(x) 是偶函数，当 x ≥ 0 时 f(x) = √x − a，若 f(−4) = 3，求 a。答案 −1。
  由偶性 f(−4)=f(4)，而 f(4)=√4−a=2−a=3，故 a=−1。
-/
example (f : ℝ → ℝ) (a : ℝ)
    (heven : ∀ x, f (-x) = f x)
    (hpos : ∀ x, 0 ≤ x → f x = Real.sqrt x - a)
    (h4 : f (-4) = 3) : a = -1 := by
  have hf4 : f 4 = 3 := by
    have := heven 4
    rw [show -4 = -(4 : ℝ) by norm_num] at h4
    rw [h4] at this
    exact this.symm
  have hp := hpos 4 (by norm_num)
  rw [hf4] at hp
  norm_num at hp
  linarith
