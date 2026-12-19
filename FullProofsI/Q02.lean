import Mathlib.Tactic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-
  2026 新高考 I 卷 第2题（原卷核对：平面向量 a,b 不共线，2a + yb = xa - 3b）
  由平面向量基本定理得 x = 2, y = -3，答案 A。
-/
example {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) (x y : ℝ)
    (hli : LinearIndependent ℝ ![a, b])
    (h : (2 : ℝ) • a + y • b = x • a + (-3 : ℝ) • b) :
    x = 2 ∧ y = -3 := by
  let c : Fin 2 → ℝ := ![2 - x, y + 3]
  have hsum : ∑ i : Fin 2, c i • ![a, b] i = 0 := by
    simp [c, Fin.sum_univ_two]
    calc
      (2 - x) • a + (y + 3) • b
          = ((2 : ℝ) • a + y • b) - (x • a + (-3 : ℝ) • b) := by
              simp only [sub_smul, add_smul, neg_smul]
              abel
      _ = 0 := by rw [h, sub_self]
  have hc := (Fintype.linearIndependent_iff.mp hli) c hsum
  have h0 : c 0 = 0 := hc 0
  have h1 : c 1 = 0 := hc 1
  simp [c] at h0 h1
  constructor <;> linarith
