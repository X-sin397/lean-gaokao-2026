import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 800000

/-
  2026 新高考 I 卷 第16题（解答题，解三角形）
  AB=3, BC=2√3, cos B=√3/3。
  (1) AC=3, cos A=1/3；(2) 建系 A(0,0),B(3,0),C(1,2√2)，由 AE⊥AC 与 DE=√6 得 CE=3√5。
-/
private noncomputable def v2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma v2_inner (a b c d : ℝ) : inner ℝ (v2 a b) (v2 c d) = a * c + b * d := by
  rw [PiLp.inner_apply]
  simp [v2, Fin.sum_univ_two, RCLike.inner_apply]
  ring

private lemma v2_norm_sq (a b : ℝ) : ‖v2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [v2, Fin.sum_univ_two]

private lemma hsqrt2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
private lemma hsqrt3 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
private lemma hsqrt6 : (Real.sqrt 6) ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
private lemma hsqrt5 : (Real.sqrt 5) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

example (AC B : ℝ) (hACpos : 0 < AC)
    (hlaw : AC ^ 2 = (3 : ℝ) ^ 2 + (2 * Real.sqrt 3) ^ 2 - 2 * 3 * (2 * Real.sqrt 3) * Real.cos B)
    (hcosB : Real.cos B = Real.sqrt 3 / 3) :
    AC = 3 ∧ ((3 : ℝ) ^ 2 + AC ^ 2 - (2 * Real.sqrt 3) ^ 2) / (2 * 3 * AC) = (1 : ℝ) / 3 := by
  rw [hcosB] at hlaw
  have hACeq : AC = 3 := by nlinarith [hlaw, hsqrt3]
  subst AC
  constructor
  · rfl
  · nlinarith [hsqrt3]

example (t lam : ℝ) (ht : 0 < t)
    (horth : inner ℝ (v2 (-t - 2 * lam) (2 * Real.sqrt 2 * lam)) (v2 1 (2 * Real.sqrt 2)) = 0)
    (hdelen : ‖v2 (-2 * lam) (2 * Real.sqrt 2 * lam)‖ = Real.sqrt 6) :
    lam = t / 6 ∧ t = 3 * Real.sqrt 2 ∧
      ‖v2 (1 - (-4 * Real.sqrt 2)) (2 * Real.sqrt 2 - 2)‖ = 3 * Real.sqrt 5 := by
  rw [v2_inner] at horth
  have hlam : lam = t / 6 := by
    nlinarith [hsqrt2]
  subst lam
  have hsq := congrArg (fun x : ℝ => x ^ 2) hdelen
  rw [v2_norm_sq] at hsq
  have htval : t = 3 * Real.sqrt 2 := by
    have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    nlinarith [hsqrt2, hsqrt6, sq_nonneg (t - 3 * Real.sqrt 2), sq_nonneg (t + 3 * Real.sqrt 2)]
  subst t
  constructor
  · rfl
  constructor
  · rfl
  · have hpos : 0 ≤ 3 * Real.sqrt 5 := by positivity
    have hn : 0 ≤ ‖v2 (1 - (-4 * Real.sqrt 2)) (2 * Real.sqrt 2 - 2)‖ := norm_nonneg _
    have hsq2 : ‖v2 (1 - (-4 * Real.sqrt 2)) (2 * Real.sqrt 2 - 2)‖ ^ 2 = (3 * Real.sqrt 5) ^ 2 := by
      rw [v2_norm_sq]
      nlinarith [hsqrt2, hsqrt5]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h | h
    · exact h
    · nlinarith
