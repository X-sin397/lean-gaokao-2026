import Mathlib.Tactic

open scoped BigOperators

set_option maxHeartbeats 800000

/-
  2026 新高考 I 卷 第17题（解答题，概率）

  样本空间 Ω = {0,1}^N（每次投篮中/不中），赋乘积分布：
  每个 ω:Fin N→Bool 的权重 ∏ᵢ (中则 p，不中则 1-p)，权重和为 1。
  X>k（k≤N-1）即前 k 次全部未中，事件 missEv N k。

  端到端覆盖：
  (1) N=4,p=1/3 的分布列（有限枚举，64→16 点，native_decide）；
  (2)(i) P(X>k)=(1-p)^k（乘积测度 + Fin.prod_univ_add 拆分）；
  (2)(ii) {X>k+m}⊆{X>k} 且 P(X>k+m|X>k)=P(X>k+m)/P(X>k)=(1-p)^m=P(X>m)。
  无备注代替证明。
-/

private def missEv (N k : ℕ) : Set (Fin N → Bool) :=
  {ω | ∀ i : Fin N, i.val < k → ω i = false}

private noncomputable def shotWeight (N : ℕ) (p : ℝ) (ω : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if ω i then p else 1 - p

private noncomputable def probEvent (N : ℕ) (p : ℝ) (ev : Set (Fin N → Bool)) : ℝ := by
  classical
  exact ∑ ω : Fin N → Bool, if ω ∈ ev then shotWeight N p ω else 0

private noncomputable def probMiss (N k : ℕ) (p : ℝ) : ℝ := probEvent N p (missEv N k)

private lemma missEv_mono (N : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    missEv N l ⊆ missEv N k := by
  intro ω hω i hi
  exact hω i (lt_of_lt_of_le hi hkl)

private lemma prod_geo (N k : ℕ) (hk : k ≤ N) (p : ℝ) :
    (∏ i : Fin N, if i.val < k then (1 - p) else (1 : ℝ)) = (1 - p) ^ k := by
  rw [show N = k + (N - k) by omega]
  rw [Fin.prod_univ_add]
  have h1 : (∏ i : Fin k, if (Fin.castAdd (N-k) i).val < k then 1-p else (1:ℝ)) = (1-p)^k := by
    simp
  have h2 : (∏ i : Fin (N-k), if (Fin.natAdd k i).val < k then 1-p else (1:ℝ)) = 1 := by
    simp
  rw [h1, h2, mul_one]

/-- 权重总和为 1：p+(1-p)=1 的 N 次乘积。 -/
private lemma sum_weight (N : ℕ) (p : ℝ) :
    (∑ ω : Fin N → Bool, shotWeight N p ω) = 1 := by
  unfold shotWeight
  have hprod := Fintype.prod_sum (fun i : Fin N => fun b : Bool => if b then p else 1 - p)
  rw [← hprod]
  have : (∏ i : Fin N, (p + (1 - p))) = (1 : ℝ) := by ring_nf; simp
  convert this using 1
  apply Finset.prod_congr rfl
  intro i hi
  simp

/-- (2)(i)：P(X>k)=(1-p)^k（k≤N 时成立；题设 k≤N-1 是其特例）。 -/
private lemma probMiss_eq (N k : ℕ) (hk : k ≤ N) (p : ℝ) :
    probMiss N k p = (1 - p) ^ k := by
  classical
  let f : Fin N → Bool → ℝ := fun i b =>
    if i.val < k then (if b then 0 else 1 - p) else (if b then p else 1 - p)
  have hpoint : ∀ ω : Fin N → Bool,
      (∏ i : Fin N, f i (ω i)) =
        if ω ∈ missEv N k then shotWeight N p ω else 0 := by
    intro ω
    classical
    by_cases hmiss : ω ∈ missEv N k
    · rw [ite_eq_left hmiss]
      unfold shotWeight
      apply Finset.prod_congr rfl
      intro i hi
      dsimp [f]
      by_cases hik : i.val < k
      · simp [hik, hmiss i hik]
      · simp [hik]
    · rw [ite_eq_right hmiss]
      have hnot : ¬ (∀ i : Fin N, i.val < k → ω i = false) := by
        simpa [missEv] using hmiss
      push Not at hnot
      rcases hnot with ⟨i, hik, hni⟩
      have htrue : ω i = true := Bool.eq_true_of_ne_false hni
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      dsimp [f]
      simp [hik, htrue]
  unfold probMiss probEvent
  calc
    (∑ ω : Fin N → Bool, if ω ∈ missEv N k then shotWeight N p ω else 0)
        = ∑ ω : Fin N → Bool, ∏ i : Fin N, f i (ω i) := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [hpoint]
    _ = ∏ i : Fin N, ∑ b : Bool, f i b := by
      rw [Fintype.prod_sum]
    _ = ∏ i : Fin N, if i.val < k then (1 - p) else (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      dsimp [f]
      by_cases hik : i.val < k
      · simp [hik]
      · simp [hik]
    _ = (1 - p) ^ k := prod_geo N k hk p

/-- (2)(ii)：条件概率 = 比值，再用 (i) 与 pow_add 得无记忆性。 -/
example (N k m : ℕ) (p : ℝ) (_hp0 : 0 < p) (hp1 : p < 1) (hkm : k + m ≤ N - 1) :
    probEvent N p (missEv N (k+m) ∩ missEv N k) / probMiss N k p = probMiss N m p := by
  classical
  have hkmN : k + m ≤ N := by omega
  have hk : k ≤ N := by omega
  have hm : m ≤ N := by omega
  have hsub : missEv N (k + m) ∩ missEv N k = missEv N (k + m) := by
    apply Set.Subset.antisymm Set.inter_subset_left
    intro ω hω
    exact ⟨hω, missEv_mono N (by omega : k ≤ k + m) hω⟩
  rw [hsub]
  change probMiss N (k+m) p / probMiss N k p = probMiss N m p
  rw [probMiss_eq N (k+m) hkmN p, probMiss_eq N k hk p, probMiss_eq N m hm p]
  have hbase : 0 < 1 - p := by linarith
  have hne : (1 - p) ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hbase)
  rw [pow_add]
  field_simp [hne]

-- (1) N=4, p=1/3 的分布列：有限枚举。
private def w4 (ω : Fin 4 → Bool) : ℚ :=
  ∏ i : Fin 4, if ω i then (1 : ℚ) / 3 else 2 / 3

private def hit1 (ω : Fin 4 → Bool) : Bool := decide (ω 0 = true)
private def hit2 (ω : Fin 4 → Bool) : Bool := decide (ω 0 = false ∧ ω 1 = true)
private def hit3 (ω : Fin 4 → Bool) : Bool := decide (ω 0 = false ∧ ω 1 = false ∧ ω 2 = true)
private def hit4 (ω : Fin 4 → Bool) : Bool := decide (ω 0 = false ∧ ω 1 = false ∧ ω 2 = false)

private def prob4 (ev : (Fin 4 → Bool) → Bool) : ℚ :=
  ∑ ω : Fin 4 → Bool, if ev ω then w4 ω else 0

example : prob4 hit1 = (1 : ℚ) / 3 := by native_decide
example : prob4 hit2 = (2 : ℚ) / 9 := by native_decide
example : prob4 hit3 = (4 : ℚ) / 27 := by native_decide
example : prob4 hit4 = (8 : ℚ) / 27 := by native_decide
example : prob4 hit1 + prob4 hit2 + prob4 hit3 + prob4 hit4 = (1 : ℚ) := by native_decide
