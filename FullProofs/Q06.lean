import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-
  2026 北京卷 第6题（原卷完整结论）
  |a| = 2, |a - b| = 2，求 |b| 的最大值，答案 D（最大值 4）。
-/
private noncomputable def vec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma vec_norm_sq (x y : ℝ) : ‖vec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vec, Fin.sum_univ_two]

private lemma vec_norm_eq_of_sq (x y r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 = r ^ 2) : ‖vec x y‖ = r := by
  have hsq : ‖vec x y‖ ^ 2 = r ^ 2 := by rw [vec_norm_sq, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
  · exact h'
  · have hn : 0 ≤ ‖vec x y‖ := norm_nonneg _
    linarith

example : (∀ (a b : EuclideanSpace ℝ (Fin 2)), ‖a‖ = 2 → ‖a - b‖ = 2 → ‖b‖ ≤ 4) ∧
    ∃ (a b : EuclideanSpace ℝ (Fin 2)), ‖a‖ = 2 ∧ ‖a - b‖ = 2 ∧ ‖b‖ = 4 := by
  constructor
  · intro a b ha hab
    calc
      ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      _ = 4 := by rw [ha, hab]; norm_num
  · refine ⟨vec 2 0, vec 4 0, ?_, ?_, ?_⟩
    · exact vec_norm_eq_of_sq 2 0 2 (by norm_num) (by norm_num)
    · have hsub : vec 2 0 - vec 4 0 = vec (-2) 0 := by
        ext i
        fin_cases i <;> norm_num [vec]
      rw [hsub]
      exact vec_norm_eq_of_sq (-2) 0 2 (by norm_num) (by norm_num)
    · exact vec_norm_eq_of_sq 4 0 4 (by norm_num) (by norm_num)
