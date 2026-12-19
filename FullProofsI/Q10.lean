import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option maxHeartbeats 800000

/-
  2026 新高考 I 卷 第10题（原卷核对：多选，答案 BC）
  坐标模型：AB 为 x 轴，方向 e=(1,0,0)；A=(a,0,0)，
  C=(0,2,0)（到 AB 距离 2），D=(t,1/2,√3/2)（到 AB 距离 1，二面角 60°）。
  B: CD² = t²+3 ≥ 3 ⟹ CD ≥ √3（真，本文件端到端）。
  C: 若 AB⊥CD（即 t=0），则 CD⊥e 且 CD⊥AD，故 CD⊥平面 ABD（真，端到端）。
  D: 反例：AB⊥平面ACD 强制 a=t=0，此时 AC·AD=1≠0，故 D 假（端到端）。
  A: 反例 A=(-1,0,0), C=(0,2,0), D=(0,1/2,√3/2)：
     到 AB 距离 2/1、二面角 π/3 均满足，但 ∠CAD=arccos(2/√10)<π/3（端到端）。

  四个选项全部端到端：无一依赖备注代替证明。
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

private lemma sub_CD (t : ℝ) :
    v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 0 2 0 = v3 t (-(3 : ℝ) / 2) (Real.sqrt 3 / 2) := by
  ext i
  fin_cases i <;> norm_num [v3]

private lemma sub_AD (a t : ℝ) :
    v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 a 0 0 = v3 (t - a) (1 / 2 : ℝ) (Real.sqrt 3 / 2) := by
  ext i
  fin_cases i <;> simp [v3]

private lemma sub_AC (a : ℝ) : v3 0 2 0 - v3 a 0 0 = v3 (-a) 2 0 := by
  ext i
  fin_cases i <;> simp [v3]

private lemma hsqrt3sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

example (t : ℝ) : Real.sqrt 3 ≤ ‖v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 0 2 0‖ := by
  rw [sub_CD]
  have hsq : ‖v3 t (-(3 : ℝ) / 2) (Real.sqrt 3 / 2)‖ ^ 2 = t ^ 2 + 3 := by
    rw [v3_norm_sq]
    nlinarith [hsqrt3sq]
  calc
    Real.sqrt 3 ≤ Real.sqrt (t ^ 2 + 3) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    _ = Real.sqrt (‖v3 t (-(3 : ℝ) / 2) (Real.sqrt 3 / 2)‖ ^ 2) := by rw [hsq]
    _ = ‖v3 t (-(3 : ℝ) / 2) (Real.sqrt 3 / 2)‖ := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

example (a t : ℝ)
    (ht : inner ℝ (v3 1 0 0) (v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 0 2 0) = 0) :
    inner ℝ (v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 0 2 0) (v3 1 0 0) = 0 ∧
    inner ℝ (v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 0 2 0)
        (v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 a 0 0) = 0 := by
  rw [sub_CD] at ht
  rw [v3_inner] at ht
  norm_num at ht
  have ht0 : t = 0 := by linarith
  subst t
  constructor
  · rw [sub_CD, v3_inner]
    norm_num
  · rw [sub_CD, sub_AD, v3_inner]
    nlinarith [hsqrt3sq]

example (a t : ℝ)
    (hAC : inner ℝ (v3 1 0 0) (v3 0 2 0 - v3 a 0 0) = 0)
    (hAD : inner ℝ (v3 1 0 0) (v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 a 0 0) = 0) :
    inner ℝ (v3 0 2 0 - v3 a 0 0) (v3 t (1 / 2 : ℝ) (Real.sqrt 3 / 2) - v3 a 0 0) ≠ 0 := by
  rw [sub_AC, v3_inner] at hAC
  norm_num at hAC
  have ha : a = 0 := by linarith
  rw [sub_AD, v3_inner] at hAD
  norm_num at hAD
  have ht : t = 0 := by linarith
  subst a
  subst t
  rw [sub_AC, sub_AD, v3_inner]
  nlinarith [hsqrt3sq]

private lemma norm_v3_eq_sqrt (a b c : ℝ) : ‖v3 a b c‖ = Real.sqrt (a^2+b^2+c^2) := by
  calc
    ‖v3 a b c‖ = Real.sqrt (‖v3 a b c‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ = Real.sqrt (a^2+b^2+c^2) := by rw [v3_norm_sq]

/-- 两向量夹角（取值于 [0,π]），用 arccos 定义。 -/
private noncomputable def angle3 (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos (inner ℝ x y / (‖x‖ * ‖y‖))

private lemma arccos_half : Real.arccos ((1 : ℝ) / 2) = Real.pi / 3 := by
  rw [show (1:ℝ)/2 = Real.cos (Real.pi/3) by rw [Real.cos_pi_div_three]]
  rw [Real.arccos_cos] <;> linarith [Real.pi_pos]

private lemma arccos_two_sqrt10 : Real.arccos (2 / Real.sqrt 10) < Real.pi / 3 := by
  have hlow : -(1:ℝ) ≤ (1:ℝ)/2 := by norm_num
  have hlt : (1:ℝ)/2 < 2/Real.sqrt 10 := by
    have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    have hs10sq : (Real.sqrt 10)^2 = (10:ℝ) := Real.sq_sqrt (by norm_num)
    rw [lt_div_iff₀ hs10]; nlinarith
  have hup : 2/Real.sqrt 10 ≤ 1 := by
    have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    have hs10sq : (Real.sqrt 10)^2 = (10:ℝ) := Real.sq_sqrt (by norm_num)
    rw [div_le_iff₀ hs10]; nlinarith
  have h := Real.arccos_lt_arccos hlow hlt hup
  rwa [arccos_half] at h

/-
  选项 A 端到端反例：A=(-1,0,0), B=(0,0,0)（直线 AB 即 x 轴），
  C=(0,2,0), D=(0,1/2,√3/2)。C、D 到 AB 的距离分别为 2、1；
  二面角 C-AB-D 即 ∠COD = arccos(1/2) = π/3（两垂足同为原点 O）。
  但 AC=(1,2,0), AD=(1,1/2,√3/2)，
  cos∠CAD = 2/(√5·√2) = 2/√10 > 1/2 = cos(π/3)，故 ∠CAD < π/3。
  这给出一个满足全部条件却使 ∠CAD<60° 的构型，A 假。
-/
example :
    ‖v3 0 2 0 - v3 0 0 0‖ = (2:ℝ) ∧
    ‖v3 0 ((1:ℝ)/2) (Real.sqrt 3/2) - v3 0 0 0‖ = (1:ℝ) ∧
    angle3 (v3 0 2 0) (v3 0 ((1:ℝ)/2) (Real.sqrt 3/2)) = Real.pi/3 ∧
    angle3 (v3 0 2 0 - v3 (-1) 0 0)
        (v3 0 ((1:ℝ)/2) (Real.sqrt 3/2) - v3 (-1) 0 0) < Real.pi/3 := by
  have hC : ‖v3 0 2 0‖ = (2:ℝ) := by
    rw [norm_v3_eq_sqrt]; norm_num [Real.sqrt_sq_eq_abs]
  have hD : ‖v3 0 ((1:ℝ)/2) (Real.sqrt 3/2)‖ = (1:ℝ) := by
    rw [norm_v3_eq_sqrt]
    have hs3 : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
    norm_num; nlinarith
  have hinnerCD : inner ℝ (v3 0 2 0) (v3 0 ((1:ℝ)/2) (Real.sqrt 3/2)) = (1:ℝ) := by
    rw [v3_inner]; norm_num
  have hAC : ‖v3 1 2 0‖ = Real.sqrt 5 := by
    rw [norm_v3_eq_sqrt]; norm_num
  have hAD : ‖v3 1 ((1:ℝ)/2) (Real.sqrt 3/2)‖ = Real.sqrt 2 := by
    rw [norm_v3_eq_sqrt]
    have hs3 : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
    rw [show (1:ℝ)^2 + ((1:ℝ)/2)^2 + (Real.sqrt 3/2)^2 = 2 by nlinarith]
  have hinnerAD : inner ℝ (v3 1 2 0) (v3 1 ((1:ℝ)/2) (Real.sqrt 3/2)) = (2:ℝ) := by
    rw [v3_inner]; norm_num
  have hsubC : v3 0 2 0 - v3 0 0 0 = v3 0 2 0 := by
    ext i; fin_cases i <;> norm_num [v3]
  have hsubD : v3 0 ((1:ℝ)/2) (Real.sqrt 3/2) - v3 0 0 0 =
      v3 0 ((1:ℝ)/2) (Real.sqrt 3/2) := by
    ext i; fin_cases i <;> norm_num [v3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [hsubC]
  · rwa [hsubD]
  · rw [angle3, hinnerCD, hC, hD]
    norm_num
    exact arccos_half
  · have hs : v3 0 2 0 - v3 (-1) 0 0 = v3 1 2 0 := by
      ext i; fin_cases i <;> norm_num [v3]
    have hs2 : v3 0 ((1:ℝ)/2) (Real.sqrt 3/2) - v3 (-1) 0 0 =
        v3 1 ((1:ℝ)/2) (Real.sqrt 3/2) := by
      ext i; fin_cases i <;> norm_num [v3]
    rw [hs, hs2, angle3, hinnerAD, hAC, hAD]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5) 2]
    norm_num
    exact arccos_two_sqrt10
