import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 10 题（多选）
  原题：设等比数列 {a_n} 的公比 q≠1，a_1>0，2a_3=a_1+a_2，记其前 n 项和为 S_n，则
  A. q = -1/2      B. S_n > 2a_1/3
  C. 2S_{n+2} = S_{n+1}+S_n      D. ∑_{k=1}^n S_k > 2n a_1/3
  原卷答案：ACD
-/

-- A：由 2a_3 = a_1 + a_2 得 q = -1/2（q≠1, a_1>0）
example (a1 q : ℝ) (ha1 : 0 < a1) (hq : q ≠ 1)
    (hrel : 2 * (a1 * q ^ 2) = a1 + a1 * q) : q = -(1 / 2 : ℝ) := by
  have hquad : 2 * q ^ 2 - q - 1 = 0 := by
    nlinarith [ha1]
  have hfac : (2 * q + 1) * (q - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exfalso; apply hq; linarith

-- 记 q = -1/2, a_n = a_1 q^(n-1)，S_n 为前 n 项和。
private noncomputable def seq (a1 : ℝ) (n : ℕ) : ℝ := a1 * (-(1/2 : ℝ)) ^ n
private noncomputable def S (a1 : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, seq a1 k

-- S 的闭式：S_n = (2a1/3)(1-(-1/2)^n)
lemma S_closed (a1 : ℝ) : ∀ n : ℕ, S a1 n = (2*a1/3) * (1 - (-(1/2 : ℝ)) ^ n) := by
  intro n
  induction n with
  | zero => simp [S, seq]
  | succ n ih =>
      rw [S, Finset.sum_range_succ, ← S]
      rw [ih]
      simp [seq]
      ring_nf

-- C 正确：2S_{n+2} = S_{n+1} + S_n
example (a1 : ℝ) (n : ℕ) : 2 * S a1 (n+2) = S a1 (n+1) + S a1 n := by
  rw [S_closed, S_closed, S_closed]
  ring

-- B 错误（取 n=2 时 S_2 = a1/2 < 2a1/3）
example (a1 : ℝ) : S a1 2 = a1 / 2 := by
  rw [S_closed]
  norm_num
  ring

-- D 正确：∑_{k=1}^n S_k = (2a1/3)(n + (1/3)(1-(-1/2)^n)) > 2n a1/3（n≥1）
lemma sumS_closed (a1 : ℝ) : ∀ n : ℕ,
    (∑ k ∈ Finset.range n, S a1 (k+1)) =
      (2*a1/3) * (n + (1/3 : ℝ) * (1 - (-(1/2 : ℝ)) ^ n)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, S_closed]
      push_cast
      ring_nf

example (a1 : ℝ) (ha1 : 0 < a1) (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, S a1 (k+1)) > 2 * n * a1 / 3 := by
  rw [sumS_closed]
  have hterm : 1 - (-(1/2 : ℝ)) ^ n > 0 := by
    have habs : |(-(1/2 : ℝ)) ^ n| = (1/2 : ℝ) ^ n := by
      rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have hlt : (1/2 : ℝ) ^ n < 1 := by
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hle : (-(1/2 : ℝ)) ^ n ≤ |(-(1/2 : ℝ)) ^ n| := le_abs_self _
    linarith
  have hpos : 0 < 2 * a1 / 3 := by positivity
  nlinarith [hterm]
