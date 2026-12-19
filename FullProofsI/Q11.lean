import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 800000

/-
  2026 新高考 I 卷 第11题（原卷核对：多选，答案 BCD）
  三等圆半径 1，圆心 C1(-1,0), C2(1,0), C3(0,√3)；直线 l: y=kx+b。
  距离 d1=|b-k|/√(1+k²), d2=|b+k|/√(1+k²), d3=|b-√3|/√(1+k²)。
  A 假：k=√3/3 时三条件不相容（端到端）。
  B 真：s1=s2=s3 恰 3 条（端到端）。
  C 真：显式构造 k=±√3 与 k=±√171/5 四条直线均满足 s1+s2+s3=3（端到端）。
  D 真：b=0 时最大值 2√21/3（端到端）。

  四个选项全部端到端，无备注代替证明。
-/
private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
private lemma sqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

private lemma sqrt_one_third : Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) = 2 * Real.sqrt 3 / 3 := by
  have hnon : 0 ≤ 2 * Real.sqrt 3 / 3 := by positivity
  have hs : (Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2)) ^ 2 = (2 * Real.sqrt 3 / 3) ^ 2 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + (Real.sqrt 3 / 3) ^ 2)]
    nlinarith [sqrt3_sq]
  have hnon2 : 0 ≤ Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) := Real.sqrt_nonneg _
  nlinarith

example (b : ℝ) :
    ¬ (|b - Real.sqrt 3 / 3| / Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) < 1 ∧
       |b + Real.sqrt 3 / 3| / Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) < 1 ∧
       |b - Real.sqrt 3| / Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) < 1) := by
  rw [sqrt_one_third]
  intro h
  have hden : 0 < 2 * Real.sqrt 3 / 3 := by positivity
  have h2 := (abs_lt.mp ((div_lt_iff₀ hden).mp h.2.1))
  have h3 := (abs_lt.mp ((div_lt_iff₀ hden).mp h.2.2))
  have hb_lt : b < Real.sqrt 3 / 3 := by
    nlinarith [h2.2]
  have hb_gt : Real.sqrt 3 / 3 < b := by
    nlinarith [h3.1, sqrt3_sq]
  linarith

/-
  B：s1=s2 ⟺ d1=d2 ⟺ |b-k|=|b+k| ⟺ bk=0。
  s1=s3 ⟺ |b-k|=|b-√3|。联合得 (k,b)=(0,√3/2) 或 (b=0,k=±√3)，恰 3 条。
-/
example (k b : ℝ) (hk : k = 0 ∨ b = 0)
    (hs13 : |b - k| = |b - Real.sqrt 3|) :
    (k = 0 ∧ b = Real.sqrt 3 / 2) ∨ (b = 0 ∧ k ^ 2 = 3) := by
  rcases hk with hk0 | hb0
  · subst k
    left
    constructor
    · rfl
    · rw [abs_eq_abs] at hs13
      rcases hs13 with hs | hs
      · exfalso
        nlinarith [sqrt3_pos]
      · linarith
  · subst b
    right
    constructor
    · rfl
    · rw [abs_eq_abs] at hs13
      rcases hs13 with hs | hs
      · nlinarith [sqrt3_sq, congrArg (fun x : ℝ => x ^ 2) hs]
      · nlinarith [sqrt3_sq, congrArg (fun x : ℝ => x ^ 2) hs]

private lemma boundD (t : ℝ) (ht : 0 < t) :
    (2 * t + 4) / Real.sqrt (t ^ 2 + 3) ≤ 2 * Real.sqrt 21 / 3 := by
  have hpos : 0 < Real.sqrt (t ^ 2 + 3) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg t])
  rw [div_le_iff₀ hpos]
  have hs21 : (Real.sqrt 21) ^ 2 = (21 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt (t ^ 2 + 3)) ^ 2 = t ^ 2 + 3 := Real.sq_sqrt (by nlinarith [sq_nonneg t])
  have hnonL : 0 ≤ 2 * t + 4 := by linarith
  have hnonR : 0 ≤ 2 * Real.sqrt 21 / 3 * Real.sqrt (t ^ 2 + 3) := by positivity
  have hsq : (2 * t + 4) ^ 2 ≤ (2 * Real.sqrt 21 / 3 * Real.sqrt (t ^ 2 + 3)) ^ 2 := by
    nlinarith [sq_nonneg (2 * t - 3)]
  nlinarith

example (k : ℝ) (hk : 2 < k ^ 2) :
    2 / Real.sqrt (1 + k ^ 2) + 2 / Real.sqrt (1 + k ^ 2) +
        2 * Real.sqrt (k ^ 2 - 2) / Real.sqrt (1 + k ^ 2) ≤ 2 * Real.sqrt 21 / 3 := by
  let t := Real.sqrt (k ^ 2 - 2)
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht2 : t ^ 2 = k ^ 2 - 2 := Real.sq_sqrt (by linarith)
  have hden : Real.sqrt (1 + k ^ 2) = Real.sqrt (t ^ 2 + 3) := by
    congr 1
    nlinarith
  rw [hden]
  have h := boundD t ht
  have hEq : 2 / Real.sqrt (t ^ 2 + 3) + 2 / Real.sqrt (t ^ 2 + 3) +
      2 * t / Real.sqrt (t ^ 2 + 3) = (2 * t + 4) / Real.sqrt (t ^ 2 + 3) := by
    ring
  rw [hEq]
  exact h

/-
  选项 C 端到端构造。三个圆半径均为 1；直线 l:y=kx+b（取 b=0）到
  C1(-1,0)、C2(1,0) 的距离均为 |k|/√(1+k²)，到 C3(0,√3) 的距离为 √3/√(1+k²)。
  弦长 s=2√(1-d²)。取 k=±√3 时 d1=d2=d3=√3/2，s1=s2=s3=1，和为 3；
  取 k=±√171/5 时 d1=d2=√171/14、d3=5√3/14，s1=s2=5/7、s3=11/7，和也为 3。
  四条直线 y=±√3·x、y=±(√171/5)·x 互不相同，故满足 s1+s2+s3=3 的直线多于 3 条。
  （D 的等号由 t=3/2 即 k²=17/4 取到。）
-/
private noncomputable def dist12 (k : ℝ) : ℝ := |k| / Real.sqrt (1 + k^2)
private noncomputable def dist3 (k : ℝ) : ℝ := Real.sqrt 3 / Real.sqrt (1 + k^2)
private noncomputable def chord (d : ℝ) : ℝ := 2 * Real.sqrt (1 - d^2)
private noncomputable def sumChord (k : ℝ) : ℝ := 2 * chord (dist12 k) + chord (dist3 k)

private lemma s171sq : (Real.sqrt 171)^2 = (171:ℝ) := Real.sq_sqrt (by norm_num)

private lemma den3 : Real.sqrt (1 + (Real.sqrt 3)^2) = (2:ℝ) := by
  rw [show (1:ℝ) + (Real.sqrt 3)^2 = (2:ℝ)^2 by nlinarith [sqrt3_sq]]
  rw [Real.sqrt_sq_eq_abs]; norm_num

private lemma den171 : Real.sqrt (1 + (Real.sqrt 171/5)^2) = (14:ℝ)/5 := by
  rw [show (1:ℝ) + (Real.sqrt 171/5)^2 = ((14:ℝ)/5)^2 by nlinarith [s171sq]]
  rw [Real.sqrt_sq_eq_abs]; norm_num

private lemma sumChord_neg (k : ℝ) : sumChord (-k) = sumChord k := by
  simp only [sumChord, dist12, dist3]
  rw [show (-k)^2 = k^2 by ring, abs_neg]

private lemma chord_s3half : chord (Real.sqrt 3 / 2) = (1:ℝ) := by
  rw [chord]
  rw [show (1:ℝ) - (Real.sqrt 3/2)^2 = ((1:ℝ)/2)^2 by nlinarith [sqrt3_sq]]
  rw [Real.sqrt_sq_eq_abs]
  norm_num

private lemma sumChord_s3 : sumChord (Real.sqrt 3) = (3:ℝ) := by
  rw [sumChord]
  have h1 : dist12 (Real.sqrt 3) = Real.sqrt 3 / 2 := by rw [dist12, den3, abs_of_pos sqrt3_pos]
  have h3 : dist3 (Real.sqrt 3) = Real.sqrt 3 / 2 := by rw [dist3, den3]
  rw [h1, h3, chord_s3half]
  norm_num

private lemma sumChord_s171 : sumChord (Real.sqrt 171/5) = (3:ℝ) := by
  rw [sumChord]
  have h1 : dist12 (Real.sqrt 171/5) = Real.sqrt 171 / 14 := by
    rw [dist12, den171, abs_of_pos (by positivity : 0 < Real.sqrt 171/5)]
    ring
  have h3 : dist3 (Real.sqrt 171/5) = 5 * Real.sqrt 3 / 14 := by
    rw [dist3, den171]; field_simp
  rw [h1, h3]
  simp only [chord]
  rw [show (1:ℝ) - (Real.sqrt 171/14)^2 = ((5:ℝ)/14)^2 by nlinarith [s171sq]]
  rw [Real.sqrt_sq_eq_abs]
  norm_num
  rw [show (1:ℝ) - (5*Real.sqrt 3/14)^2 = ((11:ℝ)/14)^2 by nlinarith [sqrt3_sq]]
  rw [Real.sqrt_sq_eq_abs]
  norm_num

private lemma sumChord_neg_s3 : sumChord (-(Real.sqrt 3)) = (3:ℝ) := by
  rw [sumChord_neg]; exact sumChord_s3
private lemma sumChord_neg_s171 : sumChord (-(Real.sqrt 171/5)) = (3:ℝ) := by
  rw [sumChord_neg]; exact sumChord_s171

example : ∃ k1 k2 k3 k4 : ℝ,
    k1 ≠ k2 ∧ k1 ≠ k3 ∧ k1 ≠ k4 ∧ k2 ≠ k3 ∧ k2 ≠ k4 ∧ k3 ≠ k4 ∧
    sumChord k1 = 3 ∧ sumChord k2 = 3 ∧ sumChord k3 = 3 ∧ sumChord k4 = 3 := by
  refine ⟨Real.sqrt 3, -(Real.sqrt 3), Real.sqrt 171/5, -(Real.sqrt 171/5), ?_, ?_, ?_, ?_, ?_, ?_,
      sumChord_s3, sumChord_neg_s3, sumChord_s171, sumChord_neg_s171⟩
  · linarith [sqrt3_pos]
  · intro h
    have hs := congrArg (fun x : ℝ => x^2) h
    nlinarith [sqrt3_sq, s171sq]
  · intro h
    have hs := congrArg (fun x : ℝ => x^2) h
    nlinarith [sqrt3_sq, s171sq]
  · intro h
    have hs := congrArg (fun x : ℝ => x^2) h
    nlinarith [sqrt3_sq, s171sq]
  · intro h
    have hs := congrArg (fun x : ℝ => x^2) h
    nlinarith [sqrt3_sq, s171sq]
  · intro h
    have hp : 0 < Real.sqrt 171 / 5 := by positivity
    linarith
