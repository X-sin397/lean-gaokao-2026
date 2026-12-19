import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 800000

/-
  2026 新高考 I 卷 第15题（解答题，几何）
  直三棱柱 ABC-A₁B₁C₁，∠ACB=90°，AC=BC，D、E 为 AB、AC₁ 中点。
  (1) DE // 平面 BCC₁B₁（中位线 DE // BC₁）；
  (2) CC₁=2，DE 与平面 ACC₁A₁ 成 45° ⟹ AC=BC=2 ⟹ DE 到平面 BCC₁B₁ 距离 = 1。
  坐标：C=(0,0,0), A=(2t,0,0), B=(0,2t,0), C₁=(0,0,2), D=(t,t,0), E=(t,0,1)。
-/
private noncomputable def v3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

private lemma v3_inner (a b c d e f : ℝ) :
    inner ℝ (v3 a b c) (v3 d e f) = a * d + b * e + c * f := by
  rw [PiLp.inner_apply]
  simp [v3, Fin.sum_univ_three, RCLike.inner_apply]
  ring

private lemma v3_norm_sq (a b c : ℝ) : ‖v3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [v3, Fin.sum_univ_three]

/-
  (1) DE 方向 = E-D = (0,-t,1)；平面 BCC₁B₁ 为 x=0，法向 n=(1,0,0)。
  DE 方向 ⊥ n 且 D 不在平面内 ⟹ DE // 平面 BCC₁B₁。
-/
example (t : ℝ) (ht : 0 < t) :
    let D := v3 t t 0
    let E := v3 t 0 1
    inner ℝ (E - D) (v3 1 0 0) = 0 ∧ inner ℝ D (v3 1 0 0) ≠ 0 := by
  dsimp
  have hsub : v3 t 0 1 - v3 t t 0 = v3 0 (-t) 1 := by
    ext i
    fin_cases i <;> simp [v3]
  constructor
  · rw [hsub, v3_inner]
    norm_num
  · rw [v3_inner]
    linarith

/-
  (2) 平面 ACC₁A₁ 为 y=0，法向 n₁=(0,1,0)，|n₁|=1。
  sin45 = |DE·n₁|/(|DE|·|n₁|) = t/√(t²+1) ⟹ t=1；距离 = |D·n| = t = 1。
-/
example (t : ℝ) (ht : 0 < t)
    (hang : |inner ℝ (v3 0 (-t) 1) (v3 0 1 0)| /
        (‖v3 0 (-t) 1‖ * ‖v3 0 1 0‖) = Real.sqrt 2 / 2) :
    t = 1 ∧ |inner ℝ (v3 t t 0) (v3 1 0 0)| = 1 := by
  have hin : inner ℝ (v3 0 (-t) 1) (v3 0 1 0) = -t := by
    rw [v3_inner]
    norm_num
  have hn1 : ‖v3 0 1 0‖ = 1 := by
    have hs := v3_norm_sq 0 1 0
    norm_num at hs
    have hnon := norm_nonneg (v3 0 1 0)
    rcases hs with h | h
    · exact h
    · nlinarith
  have hnorm : ‖v3 0 (-t) 1‖ = Real.sqrt (t ^ 2 + 1) := by
    have hs := v3_norm_sq 0 (-t) 1
    norm_num at hs
    have hnon := norm_nonneg (v3 0 (-t) 1)
    have hsqnon : 0 ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg t]
    have hs2 := Real.sq_sqrt hsqnon
    have hsqeq : ‖v3 0 (-t) 1‖ ^ 2 = (Real.sqrt (t ^ 2 + 1)) ^ 2 := by
      rw [hs, hs2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqeq with h | h
    · exact h
    · have hsqrt_non : 0 ≤ Real.sqrt (t ^ 2 + 1) := Real.sqrt_nonneg _
      nlinarith
  rw [hin, hn1, hnorm] at hang
  rw [abs_neg] at hang
  have hpos : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg t])
  rw [mul_one] at hang
  rw [div_eq_iff (ne_of_gt hpos)] at hang
  have hs21 : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    nlinarith
  rw [abs_of_pos ht] at hang
  have hsq := congrArg (fun x : ℝ => x ^ 2) hang
  have hs2 := Real.sq_sqrt (show 0 ≤ t ^ 2 + 1 by nlinarith [sq_nonneg t])
  have ht1 : t = 1 := by nlinarith [hsq, hs2, hs21, sq_nonneg (t - 1)]
  subst t
  constructor
  · rfl
  · rw [v3_inner]
    norm_num
