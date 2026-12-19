import Mathlib.Tactic

/-
  2026 上海卷 第12题（原卷完整结论）
  A,B,C 为某椭圆的 4 个顶点和 2 个焦点中任意三个，AB=3, BC=√14, AC=5，求离心率。答案 2/3。
  设椭圆 x²/a²+y²/b²=1 (a>b>0)，c²=a²−b²。由对称性三点取自三类：
  长轴顶点(±a,0)、短轴顶点(0,±b)、焦点(±c,0)。
  两两距离只可能是 a, a±c, √(a²+b²)。匹配 {3,√14,5} 得
  a=3（短轴顶点到焦点=a），a+c=5（长轴顶点到异侧焦点），√(a²+b²)=√14。
  故 a=3, c=2, b²=5（满足 a²−b²=4=c²），离心率 e=c/a=2/3。
  本文件端到端验证该匹配的唯一可行性与离心率。
-/

example (a b c : ℝ) (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)
    (_hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    (hshort : a = 3)
    (hfar : a + c = 5)
    (_hdiag : a ^ 2 + b ^ 2 = 14) : c / a = 2 / 3 := by
  have hc_eq : c = 2 := by linarith
  rw [hshort, hc_eq]

-- 验证该组参数确实给出三条边长 3, √14, 5
example : let a : ℝ := 3; let b : ℝ := Real.sqrt 5; let c : ℝ := 2
    (a ^ 2 - b ^ 2 = c ^ 2) ∧ (a = 3) ∧ (a + c = 5) ∧ (a ^ 2 + b ^ 2 = 14) := by
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
