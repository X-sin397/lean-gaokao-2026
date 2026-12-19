import Mathlib.Tactic

/-
  2026 天津卷 第11题（原卷答案 8）
  (x+2y)^4 展开式中 x^3 y 的系数：
  由二项式定理取一个 2y、三个 x，系数为 C(4,1)·2 = 8。
  下表先给出完整展开式（由 ring 严格证明），再读出 x^3 y 项系数。
-/
example (x y : ℤ) :
    (x + 2*y)^4 = x^4 + 8*x^3*y + 24*x^2*y^2 + 32*x*y^3 + 16*y^4 := by
  ring

example : (Nat.choose 4 1 : ℤ) * 2 = 8 := by norm_num
