/-
  第15题：f(x)=|x²−cos x−c²| 的四个论断 —— Mathlib 严格证明（部分）
  ① f在(-1,1]既有最小值又有最大值；② c=0时f(x)=1有3解；
  ③ c=1,x∈(-1,2]时f有最大值；④ c>0时f与y=c有4交点
  这里证明可严格验证的核心：连续性、闭区间最值存在、关键函数值。
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable def g15 (x : ℝ) : ℝ := x^2 - Real.cos x

-- g15 连续
example : Continuous g15 := by
  unfold g15
  fun_prop

-- |g15| 在闭区间 [-1,1] 上连续，最值存在（Weierstrass）
example : ∃ x ∈ Set.Icc (-1:ℝ) 1, IsMaxOn (fun x => |g15 x|) (Set.Icc (-1:ℝ) 1) x := by
  apply isCompact_Icc.exists_isMaxOn
  · exact ⟨-1, by norm_num⟩
  · have hc : Continuous g15 := by unfold g15; fun_prop
    exact (hc.abs).continuousOn

example : ∃ x ∈ Set.Icc (-1:ℝ) 1, IsMinOn (fun x => |g15 x|) (Set.Icc (-1:ℝ) 1) x := by
  apply isCompact_Icc.exists_isMinOn
  · exact ⟨-1, by norm_num⟩
  · have hc : Continuous g15 := by unfold g15; fun_prop
    exact (hc.abs).continuousOn

-- g15(0) = -1，|g15(0)| = 1
example : g15 0 = -1 := by simp [g15]
example : |g15 0| = 1 := by simp [g15]

-- 论断②核心：c=0 时 |x²−cos x|=1 ⟺ x²−cos x=1 或 x²−cos x=−1
-- x=0 是 x²−cos x=−1 的解
example : g15 0 = -1 := by simp [g15]
-- x²−cos x=−1 ⟺ x² = cos x − 1 ≤ 0（因 cos x ≤ 1），故仅 x=0（当 cos x=1）
-- 先证 cos x ≤ 1
example (x : ℝ) : Real.cos x ≤ 1 := Real.cos_le_one x

-- 方程 x²−cos x = −1 只有唯一解 x=0
-- 因 x² = cos x − 1 ≤ 0（cos x ≤ 1），且 x² ≥ 0 ⟹ x²=0 ⟹ x=0
example (x : ℝ) (h : g15 x = -1) : x = 0 := by
  unfold g15 at h
  have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
  have hx2 : x^2 = 0 := by nlinarith [sq_nonneg x]
  nlinarith

-- 方程 x²−cos x = −1 在 x=0 处成立
example : g15 0 = -1 := by simp [g15]

-- 推论：c=0 时 |g15(x)|=1 的解包含 x=0（来自 −1 分支）
example : |g15 0| = 1 := by simp [g15]
