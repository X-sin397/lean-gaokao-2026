import Mathlib.Tactic

/-
  2026 上海卷 第8题（原卷完整结论）
  随机变量 X 的分布列：P(X=−1)=a, P(X=0)=0.3, P(X=1)=b；E[X]=0.5，求 b。答案 0.6。
  归一性 a+0.3+b=1；期望 −a+b=0.5；两式相加得 2b=1.2，故 b=0.6。
-/
example (a b : ℝ)
    (hprob : a + 0.3 + b = 1)
    (hexp : (-1 : ℝ) * a + 0 * 0.3 + 1 * b = 0.5) : b = 0.6 := by
  linarith
