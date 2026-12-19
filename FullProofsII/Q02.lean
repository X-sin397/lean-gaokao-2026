import Mathlib.Tactic
import Mathlib.Data.Set.Basic

/-!
  2026 新高考 II 卷 第 2 题
  原题：已知集合 A = {0,1,3,6,9}，B = {x | sqrt x = x}，求 A ∩ B。
  A. {0,1}  B. {3,6}  C. {0,1,9}  D. {0,3,9}
  原卷答案：A
-/
example : ({0, 1, 3, 6, 9} : Set ℝ) ∩ {x : ℝ | Real.sqrt x = x} = ({0, 1} : Set ℝ) := by
  ext x
  constructor
  · intro h
    rcases h with ⟨hA, hsqrt⟩
    change Real.sqrt x = x at hsqrt
    have hx_nonneg : 0 ≤ x := by
      rw [← hsqrt]
      exact Real.sqrt_nonneg x
    have hx_sq : x ^ 2 = x := by
      calc
        x ^ 2 = (Real.sqrt x) ^ 2 := by rw [hsqrt]
        _ = x := Real.sq_sqrt hx_nonneg
    have hx01 : x = 0 ∨ x = 1 := by
      have hfac : x * (x - 1) = 0 := by nlinarith [hx_sq]
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · right
        linarith
    rcases hx01 with rfl | rfl
    · simp
    · simp
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · constructor <;> simp
    · constructor
      · simp
      · norm_num
