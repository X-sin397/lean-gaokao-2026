import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-
  2026 新高考 I 卷 第9题（原卷核对：z = 3+2i，多选）
  A: conj z = 3-2i 正确；B: |z| = √13 ≠ 5 错误；
  C: z^2 = 5+12i 正确；D: (z+3)/(z-i) = 2 ∈ ℝ 正确。答案 ACD。
-/
private def z9 : ℂ := 3 + 2 * Complex.I

example : star z9 = 3 - 2 * Complex.I := by
  apply Complex.ext
  · simp [z9]
  · simp [z9]

example : Complex.normSq z9 = 13 := by
  norm_num [z9, Complex.normSq_apply]

example : ‖z9‖ ≠ 5 := by
  intro h
  have hs := Complex.sq_norm z9
  have hn : Complex.normSq z9 = 13 := by norm_num [z9, Complex.normSq_apply]
  rw [hn] at hs
  rw [h] at hs
  norm_num at hs

example : z9 ^ 2 = 5 + 12 * Complex.I := by
  unfold z9
  ring_nf
  rw [Complex.I_sq]
  ring

example : (z9 + 3) / (z9 - Complex.I) = (2 : ℂ) := by
  have hne : z9 - Complex.I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [z9] at hr
  apply (div_eq_iff hne).2
  unfold z9
  ring
