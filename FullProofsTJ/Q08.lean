import Mathlib.Tactic

/-
  2026 天津卷 第8题（原卷答案 C）
  已知 S_{2n} - S_n = n，a_3 = 6，求 a_7 + a_8 = -3。
  由 S_{2n} - S_n = a_{n+1} + ... + a_{2n} = n：
    n=1: a_2 = 1;  n=2: a_3+a_4 = 2;  n=3: a_4+a_5+a_6 = 3;  n=4: a_5+a_6+a_7+a_8 = 4。
  代入 a_3=6 得 a_4=-4，a_5+a_6=7，故 a_7+a_8 = 4-7 = -3。
-/
example (a : ℕ → ℤ)
    (h : ∀ n : ℕ, Finset.sum (Finset.range n) (fun i => a (n + i + 1)) = n)
    (ha3 : a 3 = 6) : a 7 + a 8 = -3 := by
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num [Finset.sum_range_succ] at h1 h2 h3 h4
  omega
