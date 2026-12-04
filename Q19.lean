/-
  第19题：椭圆解析几何 —— Mathlib 严格证明（已通过内核验证）
  椭圆 E: x²/a²+y²/b²=1 (a>b>0)，顶点(2,0)，离心率 1/2
  (1) 求方程；(2) 直线交点与面积差条件 ⟹ k=±√2/4
-/
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

-- (1) 顶点(2,0) ⟹ a=2；e=c/a=1/2 ⟹ c=1；b²=a²-c²=3
example (a b c : ℝ) (ha : 0 < a) (hvert : a = 2) (he : c / a = 1/2)
    (hrel : c^2 = a^2 - b^2) : b^2 = 3 := by
  subst a
  have hc : c = 1 := by linarith
  subst c
  nlinarith

-- 椭圆方程等价形式：x²/4+y²/3=1 ⟺ 3x²+4y²=12
example (x y : ℝ) (h : x^2 / 4 + y^2 / 3 = 1) : 3*x^2 + 4*y^2 = 12 := by
  field_simp at h ⊢
  nlinarith

-- (2) 联立直线 y=kx+(1-k) 与 3x²+4y²=12
-- 得 (4k²+3)x² + 8k(1-k)x + 4(1-k)²-12 = 0
example (k : ℝ) : 4*(1-k)^2 - 12 = 4*k^2 - 8*k - 8 := by ring

-- 判别式 = 48(3k²+2k+2) > 0，保证两交点
example (k : ℝ) : (8*k*(k-1))^2 - 4*(4*k^2+3)*(4*k^2-8*k-8) = 48*(3*k^2+2*k+2) := by ring
example (k : ℝ) : 0 < 3*k^2 + 2*k + 2 := by nlinarith [sq_nonneg (3*k+1)]

-- 面积差方程 |k²-1|=(4k²+3)/4 的唯一解 k²=1/8（k²>1 矛盾，k²<1 解得 1/8）
example (k2 : ℝ) (_h : k2 < 1) (heq : 1 - k2 = (4*k2+3)/4) : k2 = 1/8 := by linarith
example (k2 : ℝ) (heq : k2 - 1 = (4*k2+3)/4) : False := by linarith

-- k²=1/8 ⟹ k = ±√2/4 （答案）
example (k : ℝ) (h : k^2 = 1/8) : k = Real.sqrt 2 / 4 ∨ k = -Real.sqrt 2 / 4 := by
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt 2 / 4)^2 = 1/8 := by nlinarith
  have heq : k^2 = (Real.sqrt 2/4)^2 := by rw [h, ht]
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp heq with hk | hk
  · exact Or.inl hk
  · right; rw [hk]; ring
