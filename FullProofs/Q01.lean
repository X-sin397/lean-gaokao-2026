import Mathlib.Tactic
import Mathlib.Order.Interval.Basic

/-
  2026 北京卷 第1题（原卷完整结论）
  M = (-1,3), N = [2,+∞)，求 M ∪ N = (-1,+∞)，答案 B。
-/
example : Set.Ioo (-1 : ℝ) 3 ∪ Set.Ici 2 = Set.Ioi (-1 : ℝ) := by
  ext x
  simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | h2
    · exact h1
    · linarith
  · intro h1
    by_cases h3 : x < 3
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr (by linarith)
