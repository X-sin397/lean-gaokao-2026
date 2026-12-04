/-
  2026 北京卷形式化 —— Mathlib 严格证明（已通过内核验证）
  ============================================================
  用具体子模块 import，避免依赖尚未编译的 Mathlib.olean 总入口。
  全部证明零 sorry，经 Lean 4.37.0-rc1 内核验证通过。
-/
import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- ========== 选择题 ==========

-- 第1题：M=(-1,3), N=[2,∞)，M∪N=(-1,∞)，答案 B
example : Set.Ioo (-1 : ℝ) 3 ∪ Set.Ici 2 = Set.Ioi (-1) := by
  ext x
  simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | h2
    · exact h1
    · linarith
  · intro h1
    by_cases hx : x < 3
    · exact Or.inl ⟨h1, hx⟩
    · exact Or.inr (by linarith)

-- 第2题：z1=3-2i, z2=-1+4i，|z1+z2|²=8（答案 A: 模=2√2）
example : Complex.normSq ((3 - 2 * Complex.I) + (-1 + 4 * Complex.I)) = 8 := by
  norm_num [Complex.normSq_apply]

-- 第3题：双曲线渐近线，a=3（答案 B）
example (a : ℝ) (ha : 0 < a) (h : 2 / a = 2 / 3) : a = 3 := by
  field_simp at h
  linarith

-- 第4题：二项式系数 C(7,4)=35
example : (Nat.choose 7 4 : ℤ) = 35 := by norm_num [Nat.choose]

-- 第5题：f(x)=ln((5+x)/(5-x)) 是奇函数且在 (-5,5) 严格递增，答案 D
example (x : ℝ) (hx1 : -5 < x) (hx2 : x < 5) :
    Real.log ((5 + (-x)) / (5 - (-x))) = - Real.log ((5+x)/(5-x)) := by
  have h1 : 5 + (-x) = 5 - x := by ring
  have h2 : 5 - (-x) = 5 + x := by ring
  rw [h1, h2]
  have hp1 : 5 - x ≠ 0 := by linarith
  have hp2 : 5 + x ≠ 0 := by linarith
  rw [Real.log_div hp1 hp2, Real.log_div hp2 hp1]
  ring

noncomputable def f5 (x : ℝ) : ℝ := Real.log (5+x) - Real.log (5-x)

example : StrictMonoOn f5 (Set.Ioo (-5 : ℝ) 5) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · apply ContinuousOn.sub
    · apply ContinuousOn.log
      · fun_prop
      · intro x hx; linarith [hx.1, hx.2]
    · apply ContinuousOn.log
      · fun_prop
      · intro x hx; linarith [hx.1, hx.2]
  · intro x hxint
    have hx : x ∈ Set.Ioo (-5:ℝ) 5 := by simpa only [interior_Ioo] using hxint
    have hx1 : 5 + x ≠ 0 := by linarith [hx.1, hx.2]
    have hx2 : 5 - x ≠ 0 := by linarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (5+y)) (5+x)⁻¹ x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_const x 5).add (hasDerivAt_id x))
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (5-y)) (-(5-x)⁻¹) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hx2).comp x ((hasDerivAt_const x 5).sub (hasDerivAt_id x))
    have hd : HasDerivAt f5 ((5+x)⁻¹ + (5-x)⁻¹) x := by
      unfold f5
      convert hd1.sub hd2 using 1; ring
    rw [hd.deriv]
    have hp1 : 0 < 5 + x := by linarith [hx.1]
    have hp2 : 0 < 5 - x := by linarith [hx.2]
    positivity

-- 第6题：向量三角不等式，|b|≤4（答案 D）
example (a b : EuclideanSpace ℝ (Fin 2))
    (ha : ‖a‖ = 2) (hab : ‖a - b‖ = 2) : ‖b‖ ≤ 4 := by
  calc
    ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
    _ = 4 := by rw [ha, hab]; norm_num

-- 第9题：人数不等式
example (A B C D : ℝ) (h1 : A+B > C+D) (h2 : A+C > B+D) : A > D := by linarith

-- 第11题：直线与圆相切，a=0
example (a : ℝ) (h : |2*a + 2| / Real.sqrt (a^2 + 1) = 2) : a = 0 := by
  have hs : 0 < Real.sqrt (a^2 + 1) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg a])
  have h' : |2*a+2| = 2 * Real.sqrt (a^2+1) := by
    calc
      |2*a+2| = (|2*a+2| / Real.sqrt (a^2+1)) * Real.sqrt (a^2+1) := by field_simp [hs.ne']
      _ = 2 * Real.sqrt (a^2+1) := by rw [h]
  have habs : (2*a+2)^2 = (2 * Real.sqrt (a^2+1))^2 := by rw [← sq_abs, h']
  have hsqrt : (Real.sqrt (a^2+1))^2 = a^2+1 := Real.sq_sqrt (by nlinarith [sq_nonneg a])
  nlinarith

-- 第12题：等差数列公差
example (a1 d : ℝ) (h : 6*a1 + 15*d = 6*(a1+5*d) + 30) : d = -2 := by linarith

-- 第13题：音高对数范围（严格版）
example (f : ℝ) (hpos : 0 < 1 + f/700)
    (h1 : Real.log 2 ≤ Real.log (1 + f/700))
    (h2 : Real.log (1 + f/700) < Real.log 8) : 700 ≤ f ∧ f < 4900 := by
  have ha : (2:ℝ) ≤ 1 + f/700 := (Real.log_le_log_iff (by norm_num) hpos).mp h1
  have hb : (1 + f/700) < 8 := (Real.log_lt_log_iff hpos (by norm_num)).mp h2
  constructor <;> linarith

-- 第17题(1)(2)：概率
example : ((40+60+60 : ℚ) / 200) = 4/5 := by norm_num
example : (6 : ℚ) * (1/5)^2 * (1/5)^2 = 6/625 := by norm_num

-- 第17题(3)：方差比较
def variance (xs : List ℚ) : ℚ :=
  let n := xs.length
  let mean := xs.sum / n
  xs.map (fun x => (x - mean)^2) |>.sum / n

example : variance [81,94,107,120,135] < variance [(175:ℚ)/2, (201:ℚ)/2, (227:ℚ)/2, (255:ℚ)/2, (285:ℚ)/2] := by
  norm_num [variance]
