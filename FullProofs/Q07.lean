import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-
  2026 北京卷 第7题（原卷完整结论）
  “存在常数 M 使 ∀n, aₙ ≤ M ≤ bₙ” 是 “∀n, aₙ ≤ bₙ” 的充分不必要条件，答案 A。
-/
example :
    (∀ (a b : ℕ → ℝ), (∃ M : ℝ, ∀ n : ℕ, a n ≤ M ∧ M ≤ b n) → ∀ n : ℕ, a n ≤ b n) ∧
    ¬ (∀ (a b : ℕ → ℝ), (∀ n : ℕ, a n ≤ b n) → ∃ M : ℝ, ∀ n : ℕ, a n ≤ M ∧ M ≤ b n) := by
  constructor
  · intro a b hM n
    rcases hM with ⟨M, hM⟩
    exact le_trans (hM n).1 (hM n).2
  · intro h
    let a : ℕ → ℝ := fun n => n
    let b : ℕ → ℝ := fun n => (n : ℝ) ^ 2
    have hab : ∀ n : ℕ, a n ≤ b n := by
      intro n
      cases n with
      | zero => norm_num [a, b]
      | succ n =>
          have hn : (1 : ℝ) ≤ (Nat.succ n : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith [sq_nonneg ((Nat.succ n : ℝ) - 1)]
    rcases h a b hab with ⟨M, hM⟩
    rcases exists_nat_gt M with ⟨n, hn⟩
    have hle : a n ≤ M := (hM n).1
    dsimp [a] at hle
    exact (not_lt_of_ge hle) hn
