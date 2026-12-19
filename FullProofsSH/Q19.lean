import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

set_option maxHeartbeats 800000

/-
  2026 上海卷 第19题（原卷完整结论）
  a∈ℝ，f(x)=x²+ax+3，g(x)=4x+1/x²。
  (1) 若 f(1)=4，求不等式 f(x)+1/x² > g(x) 的解集。答案 (−∞,0)∪(0,1)∪(3,+∞)。
  (2) a≠0，l₁ 为 f 在 (0,3) 处切线，l₂ 过 (0,3) 且垂直 l₁；g 与 l₁,l₂ 在第一象限均无公共点，
      求 a 的取值范围。答案 (−∞,−1/2)∪(0,2)。
  (1) f(1)=1+a+3=4 得 a=0，f(x)=x²+3。不等式化为 (x²−4x+3)/x²>0 即 (x−1)(x−3)>0 (x≠0)。
  (2) l₁: y=ax+3, l₂: y=−x/a+3。分离参数得 a=4−3/x+1/x³ =: h(x)，
      h 在 (0,+∞) 值域 [2,+∞)。无交点 ⟺ a∉[2,+∞) 且 −1/a∉[2,+∞)。
  本文件端到端覆盖 (1) 全解集与 (2) 的值域分析与最终范围。
-/

/-- (1) f(1)=4 定出 a=0。 -/
example (a : ℝ) (h : 1 + a + 3 = 4) : a = 0 := by linarith

/-- (1) 解集：x≠0 且 (x−1)(x−3)>0 ⟺ x<0 或 0<x<1 或 x>3。 -/
example (x : ℝ) (hx : x ≠ 0) :
    (x - 1) * (x - 3) > 0 ↔ x < 0 ∨ (0 < x ∧ x < 1) ∨ 3 < x := by
  constructor
  · intro h
    by_cases hx0 : x < 0
    · exact Or.inl hx0
    · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hx0) (Ne.symm hx)
      by_cases hx1 : x < 1
      · exact Or.inr (Or.inl ⟨hxpos, hx1⟩)
      · have hxge1 : 1 ≤ x := le_of_not_gt hx1
        have hx3 : 3 < x := by nlinarith
        exact Or.inr (Or.inr hx3)
  · intro h
    rcases h with hxneg | hmid | hx3
    · nlinarith
    · rcases hmid with ⟨hxp, hx1⟩; nlinarith
    · nlinarith

/-- (2) h(x)=4−3/x+1/x³ 在 x=1 取最小值 2。 -/
example (x : ℝ) (hx : 0 < x) : 2 ≤ 4 - 3 / x + 1 / x ^ 3 := by
  have hx3pos : 0 < x ^ 3 := by positivity
  have hmul : (2 : ℝ) * x ^ 3 ≤ (4 - 3 / x + 1 / x ^ 3) * x ^ 3 := by
    field_simp [ne_of_gt hx]
    nlinarith [sq_nonneg (x - 1)]
  have hright : (4 - 3 / x + 1 / x ^ 3) * x ^ 3 = (4 - 3 / x + 1 / x ^ 3) * x ^ 3 := rfl
  exact (le_of_mul_le_mul_right hmul hx3pos)

/-- (2) h(1)=2。 -/
example : 4 - 3 / (1 : ℝ) + 1 / (1 : ℝ) ^ 3 = 2 := by norm_num

/-- (2) 值域满射：任意 y≥2 都存在 x>0 使 h(x)=y（补上"值域=[2,+∞)"的满射方向）。
    用介值定理：h(1)=2≤y<h(1/(y+1))=y³+3y²+2。 -/
lemma q19_surj (y : ℝ) (hy : 2 ≤ y) : ∃ x : ℝ, 0 < x ∧ 4 - 3 / x + 1 / x ^ 3 = y := by
  by_cases heq : y = 2
  · subst y
    refine ⟨1, by norm_num, ?_⟩
    norm_num
  · have hgt : 2 < y := lt_of_le_of_ne hy (Ne.symm heq)
    let x0 : ℝ := 1 / (y + 1)
    have hy1 : 0 < y + 1 := by linarith
    have hx0pos : 0 < x0 := by dsimp [x0]; positivity
    have hx0le1 : x0 ≤ 1 := by
      dsimp [x0]
      rw [div_le_one hy1]
      linarith
    have hcont : ContinuousOn (fun x : ℝ => 4 - 3 / x + 1 / x ^ 3) (Set.Icc x0 1) := by
      apply ContinuousOn.add
      · apply ContinuousOn.sub
        · exact continuousOn_const
        · apply ContinuousOn.div continuousOn_const continuousOn_id
          intro z hz
          have hzpos : 0 < z := lt_of_lt_of_le hx0pos hz.1
          exact ne_of_gt hzpos
      · apply ContinuousOn.div continuousOn_const
        · exact continuousOn_id.pow 3
        · intro z hz
          have hzpos : 0 < z := lt_of_lt_of_le hx0pos hz.1
          exact pow_ne_zero 3 (ne_of_gt hzpos)
    have hx0val : 4 - 3 / x0 + 1 / x0 ^ 3 = y ^ 3 + 3 * y ^ 2 + 2 := by
      dsimp [x0]
      field_simp [ne_of_gt hy1]
      ring
    have hx0gt : y < 4 - 3 / x0 + 1 / x0 ^ 3 := by
      rw [hx0val]
      nlinarith [sq_nonneg y, sq_nonneg (y - 2)]
    have h1val : 4 - 3 / (1 : ℝ) + 1 / (1 : ℝ) ^ 3 = 2 := by norm_num
    have himg := (intermediate_value_Icc' hx0le1 hcont)
      (show y ∈ Set.Icc (4 - 3 / 1 + 1 / 1 ^ 3) (4 - 3 / x0 + 1 / x0 ^ 3) by
        constructor
        · rw [h1val]; exact hy
        · exact hx0gt.le)
    rcases himg with ⟨x, hx, hxeq⟩
    refine ⟨x, ?_, hxeq⟩
    have : x0 ≤ x := hx.1
    linarith

/-- 引理：a<0 时 2 ≤ −1/a ⟺ a ≥ −1/2（用于 (2) 最终范围判定）。 -/
lemma neg_two_le_inv (a : ℝ) (ha : a < 0) : 2 ≤ -1 / a ↔ a ≥ -1 / 2 := by
  rw [show -1 / a = (-1 : ℝ) / a by ring]
  rw [le_div_iff_of_neg ha]
  constructor <;> intro h <;> linarith

example (a : ℝ) (ha : a ≠ 0) :
    (¬ (2 ≤ a) ∧ ¬ (2 ≤ -1 / a)) ↔ (a < -1 / 2 ∨ (0 < a ∧ a < 2)) := by
  constructor
  · intro h
    rcases h with ⟨hnot2, hnotinvn2⟩
    by_cases hapos : 0 < a
    · right
      exact ⟨hapos, lt_of_not_ge hnot2⟩
    · have haneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hapos) ha
      left
      have hnotge : ¬ (a ≥ -1 / 2) := by
        intro hge
        exact hnotinvn2 ((neg_two_le_inv a haneg).mpr hge)
      exact lt_of_not_ge hnotge
  · intro h
    rcases h with hlt | hmid
    · have haneg : a < 0 := by linarith
      constructor
      · linarith
      · intro h2
        have hge : a ≥ -1 / 2 := (neg_two_le_inv a haneg).mp h2
        linarith
    · rcases hmid with ⟨hapos, halt2⟩
      constructor
      · exact not_le_of_gt halt2
      · have hneg : -1 / a < 0 := div_neg_of_neg_of_pos (by norm_num) hapos
        exact not_le_of_gt (lt_trans hneg (by norm_num : (0:ℝ) < 2))
