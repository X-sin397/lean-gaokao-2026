import Mathlib.Tactic

open scoped BigOperators

set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-
  2026 新高考 I 卷 第14题（原卷核对）
  a_1+...+a_{3n} = n²+n；存在连续 9 项成公比 q 的等比数列。
  核心链：每个三项块 B_n = a_{3n-2}+a_{3n-1}+a_{3n} = 2n。
  把 9 项按起点 mod 3 分类，得到 q³ ≤ 3/2，故 q ≤ ³√(3/2) = ³√12/2。
  本文件端到端证明：
  (1) 上界 q³ ≤ 3/2；
  (2) 达到性：显式构造 a 与 q，使 q³=3/2 且满足题设（连续 9 项从 k=3 起）。
  两者合起来即 q 的最大值确为 ³√12/2，无备注代替证明。
-/
private def blk (a : ℕ → ℝ) (n : ℕ) : ℝ := a (3 * n + 1) + a (3 * n + 2) + a (3 * n + 3)

private lemma block_eq (a : ℕ → ℝ)
    (hsum : ∀ n : ℕ, 1 ≤ n → (Finset.sum (Finset.range (3 * n)) (fun i => a (i + 1))) = (n : ℝ) ^ 2 + n) :
    ∀ n : ℕ, blk a n = 2 * (n + 1 : ℝ) := by
  intro n
  unfold blk
  by_cases hn : n = 0
  · subst n
    have h := hsum 1 (by norm_num)
    norm_num [Finset.sum_range_succ] at h ⊢
    simpa using h
  · have hp := hsum n (by omega)
    have hq := hsum (n + 1) (by omega)
    have hdiff : (Finset.sum (Finset.range (3 * (n + 1))) (fun i => a (i + 1))) -
          (Finset.sum (Finset.range (3 * n)) (fun i => a (i + 1))) =
          a (3 * n + 1) + a (3 * n + 2) + a (3 * n + 3) := by
      rw [show 3 * (n + 1) = 3 * n + 3 by ring]
      rw [show 3 * n + 3 = (3 * n + 2) + 1 by omega]
      rw [Finset.sum_range_succ]
      rw [show 3 * n + 2 = (3 * n + 1) + 1 by omega]
      rw [Finset.sum_range_succ]
      rw [show 3 * n + 1 = (3 * n) + 1 by omega]
      rw [Finset.sum_range_succ]
      ring
    push_cast at hp hq ⊢
    nlinarith

example (q : ℝ) (a : ℕ → ℝ)
    (hsum : ∀ n : ℕ, 1 ≤ n → (Finset.sum (Finset.range (3 * n)) (fun i => a (i + 1))) = (n : ℝ) ^ 2 + n)
    (hgp : ∃ k : ℕ, 1 ≤ k ∧ ∃ x : ℝ, ∀ j : ℕ, j ≤ 8 → a (k + j) = x * q ^ j) :
    q ^ 3 ≤ (3 : ℝ) / 2 := by
  rcases hgp with ⟨k, hk1, x, hg⟩
  have hblk := block_eq a hsum
  have hkmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hkmod with hk0 | hk1' | hk2
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 3 * m := ⟨k / 3, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hb1 : blk a m = x * q * (1 + q + q ^ 2) := by
      unfold blk
      rw [hg 1 (by norm_num), hg 2 (by norm_num), hg 3 (by norm_num)]
      ring
    have hb2 : blk a (m + 1) = x * q ^ 4 * (1 + q + q ^ 2) := by
      unfold blk
      rw [show 3 * (m + 1) + 1 = 3 * m + 4 by omega,
          show 3 * (m + 1) + 2 = 3 * m + 5 by omega,
          show 3 * (m + 1) + 3 = 3 * m + 6 by omega]
      rw [hg 4 (by norm_num), hg 5 (by norm_num), hg 6 (by norm_num)]
      ring
    have heq1 : x * q * (1 + q + q ^ 2) = 2 * (m + 1 : ℝ) := by
      have h := hblk m
      rw [hb1] at h
      convert h using 1 <;> push_cast <;> ring
    have heq2 : x * q ^ 4 * (1 + q + q ^ 2) = 2 * (m + 2 : ℝ) := by
      have h := hblk (m + 1)
      rw [hb2] at h
      convert h using 1 <;> push_cast <;> ring
    have hmul : x * q ^ 4 * (1 + q + q ^ 2) = q ^ 3 * (x * q * (1 + q + q ^ 2)) := by ring
    rw [heq2, heq1] at hmul
    have hq3 : q ^ 3 = (m + 2 : ℝ) / (m + 1) := by
      apply (eq_div_iff (by positivity : (m + 1 : ℝ) ≠ 0)).2
      nlinarith
    rw [hq3]
    have hmge : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    field_simp
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 3 * m + 1 := ⟨k / 3, by omega⟩
    have hb0 : blk a m = x * (1 + q + q ^ 2) := by
      unfold blk
      rw [hg 0 (by norm_num), hg 1 (by norm_num), hg 2 (by norm_num)]
      ring
    have hb1 : blk a (m + 1) = x * q ^ 3 * (1 + q + q ^ 2) := by
      unfold blk
      rw [show 3 * (m + 1) + 1 = 3 * m + 1 + 3 by omega,
          show 3 * (m + 1) + 2 = 3 * m + 1 + 4 by omega,
          show 3 * (m + 1) + 3 = 3 * m + 1 + 5 by omega]
      rw [hg 3 (by norm_num), hg 4 (by norm_num), hg 5 (by norm_num)]
      ring
    have hb2 : blk a (m + 2) = x * q ^ 6 * (1 + q + q ^ 2) := by
      unfold blk
      rw [show 3 * (m + 2) + 1 = 3 * m + 1 + 6 by omega,
          show 3 * (m + 2) + 2 = 3 * m + 1 + 7 by omega,
          show 3 * (m + 2) + 3 = 3 * m + 1 + 8 by omega]
      rw [hg 6 (by norm_num), hg 7 (by norm_num), hg 8 (by norm_num)]
      ring
    have heq0 : x * (1 + q + q ^ 2) = 2 * (m + 1 : ℝ) := by
      have h := hblk m
      rw [hb0] at h
      convert h using 1 <;> push_cast <;> ring
    have heq1 : x * q ^ 3 * (1 + q + q ^ 2) = 2 * (m + 2 : ℝ) := by
      have h := hblk (m + 1)
      rw [hb1] at h
      convert h using 1 <;> push_cast <;> ring
    have heq2 : x * q ^ 6 * (1 + q + q ^ 2) = 2 * (m + 3 : ℝ) := by
      have h := hblk (m + 2)
      rw [hb2] at h
      convert h using 1 <;> push_cast <;> ring
    have hsq : (x * q ^ 3 * (1 + q + q ^ 2)) * (x * q ^ 3 * (1 + q + q ^ 2)) =
        (x * (1 + q + q ^ 2)) * (x * q ^ 6 * (1 + q + q ^ 2)) := by ring
    rw [heq0, heq1, heq2] at hsq
    norm_num at hsq
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 3 * m + 2 := ⟨k / 3, by omega⟩
    have hb1 : blk a (m + 1) = x * q ^ 2 * (1 + q + q ^ 2) := by
      unfold blk
      rw [show 3 * (m + 1) + 1 = 3 * m + 2 + 2 by omega,
          show 3 * (m + 1) + 2 = 3 * m + 2 + 3 by omega,
          show 3 * (m + 1) + 3 = 3 * m + 2 + 4 by omega]
      rw [hg 2 (by norm_num), hg 3 (by norm_num), hg 4 (by norm_num)]
      ring
    have hb2 : blk a (m + 2) = x * q ^ 5 * (1 + q + q ^ 2) := by
      unfold blk
      rw [show 3 * (m + 2) + 1 = 3 * m + 2 + 5 by omega,
          show 3 * (m + 2) + 2 = 3 * m + 2 + 6 by omega,
          show 3 * (m + 2) + 3 = 3 * m + 2 + 7 by omega]
      rw [hg 5 (by norm_num), hg 6 (by norm_num), hg 7 (by norm_num)]
      ring
    have heq1 : x * q ^ 2 * (1 + q + q ^ 2) = 2 * (m + 2 : ℝ) := by
      have h := hblk (m + 1)
      rw [hb1] at h
      convert h using 1 <;> push_cast <;> ring
    have heq2 : x * q ^ 5 * (1 + q + q ^ 2) = 2 * (m + 3 : ℝ) := by
      have h := hblk (m + 2)
      rw [hb2] at h
      convert h using 1 <;> push_cast <;> ring
    have hmul : x * q ^ 5 * (1 + q + q ^ 2) = q ^ 3 * (x * q ^ 2 * (1 + q + q ^ 2)) := by ring
    rw [heq2, heq1] at hmul
    have hq3 : q ^ 3 = (m + 3 : ℝ) / (m + 2) := by
      apply (eq_div_iff (by positivity : (m + 2 : ℝ) ≠ 0)).2
      nlinarith
    rw [hq3]
    field_simp
    nlinarith
example : ∃ (q : ℝ) (a : ℕ → ℝ),
    q ^ 3 = (3 : ℝ) / 2 ∧
    (∀ n : ℕ, (Finset.sum (Finset.range (3 * n)) (fun i => a (i + 1))) = (n : ℝ) ^ 2 + n) ∧
    (∃ k : ℕ, 1 ≤ k ∧ ∃ x : ℝ, ∀ j : ℕ, j ≤ 8 → a (k + j) = x * q ^ j) := by
  let q : ℝ := ((3:ℝ)/2) ^ ((1:ℝ)/3)
  have hqpos : 0 < q := by positivity
  have hq3 : q ^ 3 = (3:ℝ)/2 := by
    dsimp [q]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (3:ℝ)/2)]
    norm_num
  let s : ℝ := 1 + q + q ^ 2
  have hspos : 0 < s := by dsimp [s]; positivity
  let x : ℝ := 4 / (q * s)
  have hxqs : x * q * s = (4:ℝ) := by
    dsimp [x]
    field_simp [ne_of_gt hqpos, ne_of_gt hspos]
  let base : ℕ → ℝ := fun n => if (n - 1) % 3 = 0 then 2 * (((n + 2) / 3 : ℕ) : ℝ) else 0
  have hbase1 : ∀ b : ℕ, base (3*b+1) = 2 * ((b+1:ℕ):ℝ) := by
    intro b
    dsimp [base]
    have hm : (3*b+1 - 1) % 3 = 0 := by omega
    norm_num
    ring
  have hbase2 : ∀ b : ℕ, base (3*b+2) = 0 := by
    intro b
    dsimp [base]
    simp
  have hbase3 : ∀ b : ℕ, base (3*b+3) = 0 := by
    intro b
    dsimp [base]
    simp
  let a : ℕ → ℝ := fun n =>
    if n = 0 then 0
    else if n = 1 then 2 - x
    else if n = 2 then 0
    else if n ≤ 11 then x * q ^ (n - 3)
    else if n = 12 then 8 - x * q ^ 7 - x * q ^ 8
    else base n
  have ha1 : a 1 = 2 - x := by simp [a]
  have ha2 : a 2 = 0 := by simp [a]
  have haGP : ∀ j : ℕ, j ≤ 8 → a (3 + j) = x * q ^ j := by
    intro j hj
    have hn1 : 3 + j ≠ 1 := by omega
    have hn2 : 3 + j ≠ 2 := by omega
    have hn0 : 3 + j ≠ 0 := by omega
    have hle : 3 + j ≤ 11 := by omega
    simp [a, hn1, hn2, hle]
  have ha12 : a 12 = 8 - x * q ^ 7 - x * q ^ 8 := by
    have hn0 : (12:ℕ) ≠ 0 := by norm_num
    have hn1 : (12:ℕ) ≠ 1 := by norm_num
    have hn2 : (12:ℕ) ≠ 2 := by norm_num
    have hle : ¬ (12 ≤ 11) := by norm_num
    simp [a, hn1, hn2, hle]
  have hblk0 : blk a 0 = (2:ℝ) := by
    unfold blk
    rw [ha1, ha2, haGP 0 (by norm_num)]
    ring
  have hblk1 : blk a 1 = (4:ℝ) := by
    unfold blk
    rw [haGP 1 (by norm_num), haGP 2 (by norm_num), haGP 3 (by norm_num)]
    rw [show x * q ^ 1 + x * q ^ 2 + x * q ^ 3 = x * q * s by dsimp [s]; ring]
    exact hxqs
  have hblk2 : blk a 2 = (6:ℝ) := by
    unfold blk
    rw [haGP 4 (by norm_num), haGP 5 (by norm_num), haGP 6 (by norm_num)]
    rw [show x * q ^ 4 + x * q ^ 5 + x * q ^ 6 = q ^ 3 * (x * q * s) by dsimp [s]; ring]
    rw [hxqs, hq3]
    norm_num
  have hblk3 : blk a 3 = (8:ℝ) := by
    unfold blk
    rw [haGP 7 (by norm_num), haGP 8 (by norm_num), ha12]
    ring
  have ha_far : ∀ n : ℕ, 13 ≤ n → a n = base n := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    have hle : ¬ n ≤ 11 := by omega
    have h12 : n ≠ 12 := by omega
    simp [a, hn0, hn1, hn2, hle, h12]
  have hblk_ge : ∀ b : ℕ, 4 ≤ b → blk a b = 2 * (b + 1 : ℝ) := by
    intro b hb
    unfold blk
    have h1 : 13 ≤ 3*b+1 := by omega
    have h2 : 13 ≤ 3*b+2 := by omega
    have h3 : 13 ≤ 3*b+3 := by omega
    rw [ha_far (3*b+1) h1, ha_far (3*b+2) h2, ha_far (3*b+3) h3]
    rw [hbase1 b, hbase2 b, hbase3 b]
    norm_num
  have hblk_all : ∀ b : ℕ, blk a b = 2 * (b + 1 : ℝ) := by
    intro b
    by_cases hb : b ≤ 3
    · interval_cases b
      · norm_num; exact hblk0
      · norm_num; exact hblk1
      · norm_num; exact hblk2
      · norm_num; exact hblk3
    · exact hblk_ge b (by omega)
  have hsplit : ∀ n : ℕ,
      (Finset.sum (Finset.range (3*(n+1))) (fun i => a (i+1))) =
      (Finset.sum (Finset.range (3*n)) (fun i => a (i+1))) + blk a n := by
    intro n
    unfold blk
    rw [show 3*(n+1) = 3*n+3 by ring]
    rw [show 3*n+3 = (3*n+2)+1 by omega]
    rw [Finset.sum_range_succ]
    rw [show 3*n+2 = (3*n+1)+1 by omega]
    rw [Finset.sum_range_succ]
    rw [show 3*n+1 = (3*n)+1 by omega]
    rw [Finset.sum_range_succ]
    ring
  have hsum_all : ∀ n : ℕ, (Finset.sum (Finset.range (3*n)) (fun i => a (i+1))) = (n:ℝ)^2 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hsplit n, ih, hblk_all n]
      push_cast
      ring
  refine ⟨q, a, hq3, hsum_all, ?_⟩
  refine ⟨3, by norm_num, x, ?_⟩
  exact haGP
