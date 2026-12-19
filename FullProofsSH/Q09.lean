import Mathlib.Tactic

/-
  2026 上海卷 第9题（原卷完整结论）
  等差数列 {a_n} 中 a₁=0，d 为公差，S_n 为前 n 项和。若 S_n 中至少有两项介于 (0,1)，
  求 d 的取值范围。答案 (0, 1/3)。
  S_n = n(n−1)/2 · d。S₁=0, S₂=d, S₃=3d, S₄=6d, …
  若 d≤0 则各项 S_n≤0，无项落入 (0,1)；故 d>0，此时 {S_n}_{n≥2} 递增。
  至少两项落入 (0,1) ⟺ S₂=d<1 且 S₃=3d<1 ⟺ 0<d<1/3。
-/

private noncomputable def T (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
private noncomputable def S (d : ℝ) (n : ℕ) : ℝ := T n * d

private lemma T_zero_one (n : ℕ) (hn : n = 0 ∨ n = 1) : T n = 0 := by
  rcases hn with rfl | rfl <;> norm_num [T]

private lemma T_nonneg (n : ℕ) : 0 ≤ T n := by
  unfold T
  have hn : (0 : ℝ) ≤ n := by positivity
  by_cases hn0 : n = 0
  · subst n; norm_num
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    nlinarith

example (d : ℝ) :
    (∃ m n : ℕ, m < n ∧ 0 < S d m ∧ S d m < 1 ∧ 0 < S d n ∧ S d n < 1)
      ↔ (0 < d ∧ d < 1 / 3) := by
  constructor
  · rintro ⟨m, n, hmn, hm0, hm1, hn0, hn1⟩
    have dpos : 0 < d := by
      by_contra hnot
      have hdle : d ≤ 0 := le_of_not_gt hnot
      have hTm := T_nonneg m
      have : S d m ≤ 0 := by dsimp [S]; nlinarith
      linarith
    have hn_ge3 : 3 ≤ n := by
      have hm_ge2 : 2 ≤ m := by
        by_contra h
        have hmle : m ≤ 1 := by omega
        have hm_zero : T m = 0 := T_zero_one m (by omega)
        dsimp [S] at hm0
        rw [hm_zero] at hm0
        norm_num at hm0
      omega
    have hTn_ge3 : 3 ≤ T n := by
      unfold T
      have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn_ge3
      nlinarith
    have h3dlt : 3 * d < 1 := by
      have hnS : S d n = T n * d := rfl
      have hTpos : 0 < T n := by linarith
      nlinarith [hn1]
    constructor
    · exact dpos
    · nlinarith
  · rintro ⟨hdpos, hdlt⟩
    refine ⟨2, 3, by norm_num, ?_, ?_, ?_, ?_⟩
    · dsimp [S, T]; norm_num; exact hdpos
    · dsimp [S, T]; norm_num; nlinarith
    · dsimp [S, T]; norm_num; nlinarith
    · dsimp [S, T]; norm_num; nlinarith
