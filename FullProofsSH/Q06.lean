import Mathlib.Tactic

/-
  2026 上海卷 第6题（原卷完整结论）
  (x²+x)⁵ 的二项展开式中 x⁷ 项的系数。答案 10。
  通项 C(5,r)·(x²)^(5−r)·x^r = C(5,r)x^(10−r)，令 10−r=7 得 r=3，系数 C(5,3)=10。
-/
example : ((Polynomial.X ^ 2 + Polynomial.X) ^ 5 : Polynomial ℕ).coeff 7 = 10 := by
  ring_nf
  simp

example : Nat.choose 5 3 = 10 := by norm_num [Nat.choose]
