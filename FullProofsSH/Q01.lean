import Mathlib.Tactic

/-
  2026 上海卷 第1题（原卷完整结论）
  集合 A = {2, a+1}，且 -1 ∈ A，求 a。答案 a = -2。
  由 -1 ∈ A 且 2 ≠ -1，只能 a+1 = -1，故 a = -2。
-/
example (a : ℝ) (h : (-1 : ℝ) ∈ ({2, a + 1} : Set ℝ)) : a = -2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h2 | ha
  · norm_num at h2
  · linarith
