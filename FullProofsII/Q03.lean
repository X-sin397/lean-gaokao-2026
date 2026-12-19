import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
  2026 新高考 II 卷 第 3 题
  原题：已知向量 a, b 满足 |a + b| = 1，|a - b| = sqrt 3，求 a · b。
  A. 1/2   B. 1/3   C. -1/3   D. -1/2
  原卷答案：D
  推导：|a+b|^2 - |a-b|^2 = 4 (a·b)，即 1 - 3 = 4 (a·b)，得 a·b = -1/2。
-/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (h1 : ‖a + b‖ = 1) (h2 : ‖a - b‖ = Real.sqrt 3) :
    inner ℝ a b = -(1 / 2 : ℝ) := by
  have hs1 : ‖a + b‖ ^ 2 = 1 := by rw [h1]; norm_num
  have hs2 : ‖a - b‖ ^ 2 = 3 := by
    rw [h2, sq]
    exact Real.mul_self_sqrt (by norm_num)
  have e1 := norm_add_sq_real a b
  have e2 := norm_sub_sq_real a b
  rw [hs1] at e1
  rw [hs2] at e2
  linarith
