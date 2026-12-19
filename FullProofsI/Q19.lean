import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxHeartbeats 800000

/-
  2026 新高考 I 卷 第19题（解答题，函数新定义）
  f(x)=2^x (x<0)；D(x₀)={d | f(x₀+d)>f(x₀)}。
  (1) D(-1)=(0,3/2)（端到端）。
  (2) f 奇、f(x₁)≤f(x₂)、x₁x₂≠0 ⟹ D(x₂)⊆D(x₁)：
      先刻画 D(x₀) 三种情形（负/零/正），再按 x₁,x₂ 符号分三类（端到端）。
  (3)(i) 条件①② ⟹ f(0)≥1（反证 + log 构造 t∈(-2,0)，端到端）。
  (3)(ii) 条件①② ⟹ f 在 (0,+∞) 严格递增（先证 x>0 时 f(x)≤0，端到端）。
  无备注代替证明。
-/
private def D1 (f : ℝ → ℝ) (x₀ : ℝ) : Set ℝ := {d : ℝ | f (x₀ + d) > f x₀}

private lemma two_pow_lt_two_pow {x y : ℝ} (h : x < y) : (2 : ℝ) ^ x < (2 : ℝ) ^ y := by
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)) h

private lemma two_pow_le_two_pow {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y := by
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).monotone h

private lemma two_pow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x

private lemma odd_zero (f : ℝ → ℝ) (hodd : ∀ x, f (-x) = -f x) : f 0 = 0 := by
  have h := hodd 0
  norm_num at h
  linarith

private lemma odd_pos (f : ℝ → ℝ) (hodd : ∀ x, f (-x) = -f x)
    (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x) :
    ∀ x : ℝ, 0 < x → f x = -((2:ℝ)^(-x)) := by
  intro x hx
  have h := hodd x
  have hneg : -x < 0 := by linarith
  rw [hfneg (-x) hneg] at h
  linarith

/-- (1)：D(-1)=(0,3/2)。 -/
example (f : ℝ → ℝ) (hfneg : ∀ x : ℝ, x < 0 → f x = (2 : ℝ) ^ x)
    (hfnonneg : ∀ x : ℝ, 0 ≤ x → f x = 1 - x) :
    D1 f (-1) = Set.Ioo (0 : ℝ) (3 / 2) := by
  ext d
  simp only [D1, Set.mem_ofPred_eq]
  rw [hfneg (-1) (by norm_num)]
  have hpow : (2 : ℝ) ^ (-(1 : ℝ)) = (1 : ℝ) / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hpow]
  constructor
  · intro h
    by_cases hneg : -1 + d < 0
    · rw [hfneg (-1 + d) hneg] at h
      have hd1 : 0 < d := by
        by_contra hnot
        have hdle : d ≤ 0 := le_of_not_gt hnot
        have hle : (-1 : ℝ) + d ≤ -1 := by linarith
        have hlepow : (2 : ℝ) ^ ((-1 : ℝ) + d) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
          two_pow_le_two_pow hle
        rw [hpow] at hlepow
        linarith
      have hd2 : d < 3 / 2 := by linarith
      exact ⟨hd1, hd2⟩
    · rw [hfnonneg (-1 + d) (le_of_not_gt hneg)] at h
      constructor <;> linarith
  · intro hd
    rcases hd with ⟨hd1, hd2⟩
    by_cases hneg : -1 + d < 0
    · rw [hfneg (-1 + d) hneg]
      rw [← hpow]
      apply two_pow_lt_two_pow
      linarith
    · rw [hfnonneg (-1 + d) (le_of_not_gt hneg)]
      linarith

/- (2) 的 D(x₀) 三种刻画。 -/
private lemma D_neg (f : ℝ → ℝ) (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x)
    (hodd : ∀ x, f (-x) = -f x) {x₀ : ℝ} (hx₀ : x₀ < 0) :
    D1 f x₀ = Set.Ioo 0 (-x₀) := by
  ext d
  simp only [D1, Set.mem_ofPred_eq, Set.mem_Ioo]
  have hfx0 : f x₀ = (2:ℝ)^x₀ := hfneg x₀ hx₀
  have hfx0pos : 0 < f x₀ := by rw [hfx0]; exact two_pow_pos _
  constructor
  · intro h
    by_cases hsum : x₀ + d < 0
    · have hfd : f (x₀+d) = (2:ℝ)^(x₀+d) := hfneg (x₀+d) hsum
      rw [hfd, hfx0] at h
      have hdpos : 0 < d := by
        by_contra hnot
        have hdle : d ≤ 0 := le_of_not_gt hnot
        have hle : x₀ + d ≤ x₀ := by linarith
        have := two_pow_le_two_pow hle
        linarith
      have hdlt : d < -x₀ := by linarith
      exact ⟨hdpos, hdlt⟩
    · by_cases hzero : x₀ + d = 0
      · rw [hzero, odd_zero f hodd] at h
        linarith
      · have hpos : 0 < x₀ + d := lt_of_le_of_ne (le_of_not_gt hsum) (Ne.symm hzero)
        rw [odd_pos f hodd hfneg (x₀+d) hpos] at h
        have hnegpow : -((2:ℝ)^(-(x₀+d))) < 0 := by
          have := two_pow_pos (-(x₀+d)); linarith
        linarith
  · rintro ⟨hdpos, hdlt⟩
    have hsum : x₀ + d < 0 := by linarith
    rw [hfneg (x₀+d) hsum, hfx0]
    apply two_pow_lt_two_pow
    linarith

private lemma D_zero (f : ℝ → ℝ) (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x)
    (hodd : ∀ x, f (-x) = -f x) : D1 f 0 = Set.Iio 0 := by
  ext d
  simp only [D1, Set.mem_ofPred_eq, Set.mem_Iio]
  rw [zero_add, odd_zero f hodd]
  constructor
  · intro h
    by_cases hd : d < 0
    · exact hd
    · by_cases hz : d = 0
      · rw [hz] at h
        rw [odd_zero f hodd] at h
        linarith
      · have hp : 0 < d := lt_of_le_of_ne (le_of_not_gt hd) (Ne.symm hz)
        rw [odd_pos f hodd hfneg d hp] at h
        have : -((2:ℝ)^(-d)) < 0 := by have := two_pow_pos (-d); linarith
        linarith
  · intro hd
    rw [hfneg d hd]
    exact two_pow_pos d

private lemma D_pos (f : ℝ → ℝ) (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x)
    (hodd : ∀ x, f (-x) = -f x) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    D1 f x₀ = Set.Iic (-x₀) ∪ Set.Ioi 0 := by
  ext d
  simp only [D1, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
  have hfx0 : f x₀ = -((2:ℝ)^(-x₀)) := odd_pos f hodd hfneg x₀ hx₀
  have hfx0neg : f x₀ < 0 := by rw [hfx0]; have := two_pow_pos (-x₀); linarith
  constructor
  · intro h
    by_cases hsum : x₀ + d < 0
    · left; linarith
    · by_cases hz : x₀ + d = 0
      · left; linarith
      · have hp : 0 < x₀ + d := lt_of_le_of_ne (le_of_not_gt hsum) (Ne.symm hz)
        rw [odd_pos f hodd hfneg (x₀+d) hp, hfx0] at h
        have hlt : (2:ℝ)^(-(x₀+d)) < (2:ℝ)^(-x₀) := by linarith
        have hxl : -(x₀+d) < -x₀ :=
          (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).lt_iff_lt.mp hlt
        right; linarith
  · intro h
    rcases h with hdle | hdpos
    · by_cases hsum : x₀ + d < 0
      · rw [hfneg (x₀+d) hsum, hfx0]
        have hpos := two_pow_pos (x₀+d)
        linarith
      · have hz : x₀ + d = 0 := by linarith
        rw [hz, odd_zero f hodd, hfx0]
        linarith
    · have hsum : 0 < x₀ + d := by linarith
      rw [odd_pos f hodd hfneg (x₀+d) hsum, hfx0]
      have hxl : -(x₀+d) < -x₀ := by linarith
      have hlt : (2:ℝ)^(-(x₀+d)) < (2:ℝ)^(-x₀) := two_pow_lt_two_pow hxl
      linarith

/-- (2)：f 奇，f(x₁)≤f(x₂)，x₁x₂≠0 ⟹ D(x₂)⊆D(x₁)。 -/
example (f : ℝ → ℝ) (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x)
    (hodd : ∀ x, f (-x) = -f x)
    {x₁ x₂ : ℝ} (hle : f x₁ ≤ f x₂) (hne : x₁ * x₂ ≠ 0) :
    D1 f x₂ ⊆ D1 f x₁ := by
  have hx1ne : x₁ ≠ 0 := by intro h; subst x₁; simp at hne
  have hx2ne : x₂ ≠ 0 := by intro h; subst x₂; simp at hne
  rcases lt_or_gt_of_ne hx1ne with hx1neg | hx1pos
  · rcases lt_or_gt_of_ne hx2ne with hx2neg | hx2pos
    · rw [D_neg f hfneg hodd hx1neg, D_neg f hfneg hodd hx2neg]
      rw [hfneg x₁ hx1neg, hfneg x₂ hx2neg] at hle
      have hxle : x₁ ≤ x₂ := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).le_iff_le.mp hle
      intro d hd
      simp only [Set.mem_Ioo] at hd ⊢
      exact ⟨hd.1, lt_of_lt_of_le hd.2 (by linarith)⟩
    · rw [hfneg x₁ hx1neg] at hle
      rw [odd_pos f hodd hfneg x₂ hx2pos] at hle
      have hp1 := two_pow_pos x₁
      have hp2 := two_pow_pos (-x₂)
      linarith
  · rcases lt_or_gt_of_ne hx2ne with hx2neg | hx2pos
    · rw [D_neg f hfneg hodd hx2neg, D_pos f hfneg hodd hx1pos]
      intro d hd
      simp only [Set.mem_Ioo] at hd
      exact Or.inr hd.1
    · rw [D_pos f hfneg hodd hx1pos, D_pos f hfneg hodd hx2pos]
      rw [odd_pos f hodd hfneg x₁ hx1pos, odd_pos f hodd hfneg x₂ hx2pos] at hle
      have hxle : x₁ ≤ x₂ := by
        have := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).le_iff_le.mp
          (by linarith : (2:ℝ)^(-x₂) ≤ (2:ℝ)^(-x₁))
        linarith
      intro d hd
      rcases hd with hd | hd
      · simp only [Set.mem_Iic] at hd
        left; simp only [Set.mem_Iic]; linarith
      · simp only [Set.mem_Ioi] at hd
        right; exact hd

/- (3) 的公共引理。 -/
private lemma D_neg_nonneg (f : ℝ → ℝ) (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x)
    {x₁ : ℝ} (hx₁ : x₁ < 0) : ∀ d : ℝ, d ∈ D1 f x₁ → 0 ≤ d := by
  intro d hd
  by_contra hnot
  have hdneg : d < 0 := lt_of_not_ge hnot
  have hsum : x₁ + d < 0 := by linarith
  have hlt : x₁ + d < x₁ := by linarith
  simp only [D1, Set.mem_ofPred_eq] at hd
  rw [hfneg (x₁+d) hsum, hfneg x₁ hx₁] at hd
  linarith [two_pow_lt_two_pow hlt]

private lemma pow_neg_one : (2:ℝ)^(-1:ℝ) = (1:ℝ)/2 := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private lemma log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- 若 u>0 且 f(u)>0，则 f(0)≤f(u)。 -/
private lemma pos_f0_le (f : ℝ → ℝ)
    (hcond1 : ∀ x1 x2 : ℝ, f x1 ≤ f x2 → D1 f x2 ⊆ D1 f x1)
    (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x)
    {u : ℝ} (hu : 0 < u) (hfu : 0 < f u) : f 0 ≤ f u := by
  let y : ℝ := min (f u) 1 / 2
  have hypos : 0 < y := by dsimp [y]; positivity
  have hylt1 : y < 1 := by dsimp [y]; have := min_le_right (f u) (1:ℝ); linarith
  have hyle : y ≤ f u := by dsimp [y]; have hm := min_le_left (f u) (1:ℝ); linarith
  let x1 : ℝ := Real.log y / Real.log 2
  have hx1neg : x1 < 0 := by dsimp [x1]; exact div_neg_of_neg_of_pos (Real.log_neg hypos hylt1) log2pos
  have hx1pow : (2:ℝ)^x1 = y := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp [x1]
    field_simp [ne_of_gt log2pos]
    rw [Real.exp_log hypos]
  have hfx1 : f x1 = y := by rw [hfneg x1 hx1neg, hx1pow]
  have hsub1 : D1 f u ⊆ D1 f x1 := hcond1 x1 u (by rw [hfx1]; exact hyle)
  have hnegnot : -u ∉ D1 f u := by
    intro hd
    have hd1 := hsub1 hd
    have hnon := D_neg_nonneg f hfneg hx1neg (-u) hd1
    linarith
  simp only [D1, Set.mem_ofPred_eq] at hnegnot
  push Not at hnegnot
  simpa [add_neg_cancel_right] using hnegnot

/-- (3)(i)：f(0)≥1。 -/
example (f : ℝ → ℝ)
    (hcond1 : ∀ x1 x2 : ℝ, f x1 ≤ f x2 → D1 f x2 ⊆ D1 f x1)
    (hcond2 : ∀ x : ℝ, 0 < x → x < 1 → f x < f 0)
    (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x) : f 0 ≥ (1:ℝ) := by
  by_contra hnot
  have hf0lt : f 0 < (1:ℝ) := lt_of_not_ge hnot
  have hex : ∃ t : ℝ, -2 < t ∧ t < 0 ∧ f 0 ≤ (2:ℝ)^t := by
    by_cases hle : f 0 ≤ (1:ℝ)/2
    · refine ⟨-1, by norm_num, by norm_num, ?_⟩
      rwa [pow_neg_one]
    · have hf0gt : (1:ℝ)/2 < f 0 := lt_of_not_ge hle
      have hf0pos : 0 < f 0 := by linarith
      let t : ℝ := Real.log (f 0) / (2 * Real.log 2)
      have hlogneg : Real.log (f 0) < 0 := Real.log_neg hf0pos hf0lt
      have hloggt : -Real.log 2 < Real.log (f 0) := by
        have h := Real.log_lt_log (by norm_num : (0:ℝ) < (1:ℝ)/2) hf0gt
        rw [show Real.log ((1:ℝ)/2) = -Real.log 2 by
          rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
          norm_num] at h
        exact h
      have htneg : t < 0 := by dsimp [t]; exact div_neg_of_neg_of_pos hlogneg (by positivity)
      have htgt : -2 < t := by
        dsimp [t]
        rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.log 2)]
        nlinarith
      have hpow : (2:ℝ)^t = Real.exp (Real.log (f 0) / 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
        dsimp [t]
        field_simp [ne_of_gt log2pos]
      have hpowgt : f 0 < (2:ℝ)^t := by
        rw [hpow]
        have hloglt : Real.log (f 0) < Real.log (f 0) / 2 := by linarith
        have := Real.exp_lt_exp.mpr hloglt
        rwa [Real.exp_log hf0pos] at this
      exact ⟨t, htgt, htneg, le_of_lt hpowgt⟩
  rcases hex with ⟨t, htgt, htneg, hft⟩
  have hftval : f t = (2:ℝ)^t := hfneg t htneg
  have hsub : D1 f t ⊆ D1 f 0 := hcond1 0 t (by rwa [hftval])
  let d : ℝ := -t/2
  have hdpos : 0 < d := by dsimp [d]; linarith
  have hdlt : d < 1 := by dsimp [d]; linarith
  have htd : t + d = t/2 := by dsimp [d]; ring
  have hdmem : d ∈ D1 f t := by
    simp only [D1, Set.mem_ofPred_eq]
    rw [htd, hfneg (t/2) (by linarith), hftval]
    apply two_pow_lt_two_pow
    linarith
  have hdmem0 : d ∈ D1 f 0 := hsub hdmem
  simp only [D1, Set.mem_ofPred_eq, zero_add] at hdmem0
  have hcontra := hcond2 d hdpos hdlt
  linarith

/-- (3)(ii)：f 在 (0,+∞) 严格递增。 -/
example (f : ℝ → ℝ)
    (hcond1 : ∀ x1 x2 : ℝ, f x1 ≤ f x2 → D1 f x2 ⊆ D1 f x1)
    (hcond2 : ∀ x : ℝ, 0 < x → x < 1 → f x < f 0)
    (hfneg : ∀ x : ℝ, x < 0 → f x = (2:ℝ)^x) :
    ∀ x : ℝ, 0 < x → ∀ d : ℝ, 0 < d → f (x+d) > f x := by
  have hf0ge : f 0 ≥ (1:ℝ) := by
    by_contra hnot
    have hf0lt : f 0 < (1:ℝ) := lt_of_not_ge hnot
    have hex : ∃ t : ℝ, -2 < t ∧ t < 0 ∧ f 0 ≤ (2:ℝ)^t := by
      by_cases hle : f 0 ≤ (1:ℝ)/2
      · refine ⟨-1, by norm_num, by norm_num, ?_⟩
        rwa [pow_neg_one]
      · have hf0gt : (1:ℝ)/2 < f 0 := lt_of_not_ge hle
        have hf0pos : 0 < f 0 := by linarith
        let t : ℝ := Real.log (f 0) / (2 * Real.log 2)
        have hlogneg : Real.log (f 0) < 0 := Real.log_neg hf0pos hf0lt
        have hloggt : -Real.log 2 < Real.log (f 0) := by
          have h := Real.log_lt_log (by norm_num : (0:ℝ) < (1:ℝ)/2) hf0gt
          rw [show Real.log ((1:ℝ)/2) = -Real.log 2 by
            rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
            norm_num] at h
          exact h
        have htneg : t < 0 := by dsimp [t]; exact div_neg_of_neg_of_pos hlogneg (by positivity)
        have htgt : -2 < t := by
          dsimp [t]
          rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.log 2)]
          nlinarith
        have hpow : (2:ℝ)^t = Real.exp (Real.log (f 0) / 2) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
          dsimp [t]
          field_simp [ne_of_gt log2pos]
        have hpowgt : f 0 < (2:ℝ)^t := by
          rw [hpow]
          have hloglt : Real.log (f 0) < Real.log (f 0) / 2 := by linarith
          have := Real.exp_lt_exp.mpr hloglt
          rwa [Real.exp_log hf0pos] at this
        exact ⟨t, htgt, htneg, le_of_lt hpowgt⟩
    rcases hex with ⟨t, htgt, htneg, hft⟩
    have hftval : f t = (2:ℝ)^t := hfneg t htneg
    have hsub : D1 f t ⊆ D1 f 0 := hcond1 0 t (by rwa [hftval])
    let d : ℝ := -t/2
    have hdpos : 0 < d := by dsimp [d]; linarith
    have hdlt : d < 1 := by dsimp [d]; linarith
    have htd : t + d = t/2 := by dsimp [d]; ring
    have hdmem : d ∈ D1 f t := by
      simp only [D1, Set.mem_ofPred_eq]
      rw [htd, hfneg (t/2) (by linarith), hftval]
      apply two_pow_lt_two_pow
      linarith
    have hdmem0 : d ∈ D1 f 0 := hsub hdmem
    simp only [D1, Set.mem_ofPred_eq, zero_add] at hdmem0
    have hcontra := hcond2 d hdpos hdlt
    linarith
  have hposimp : ∀ u : ℝ, 0 < u → 0 < f u → (1:ℝ) ≤ u := by
    intro u hu hfu
    have hf0le := pos_f0_le f hcond1 hfneg hu hfu
    by_contra hult
    have hult1 : u < 1 := lt_of_not_ge hult
    have hc := hcond2 u hu hult1
    linarith
  have hnonpos : ∀ x : ℝ, 0 < x → f x ≤ 0 := by
    intro x0 hx0
    by_contra hnotle
    have hf0pos : 0 < f x0 := lt_of_not_ge hnotle
    have hf0le := pos_f0_le f hcond1 hfneg hx0 hf0pos
    have hfx0ge1 : f x0 ≥ 1 := by linarith
    have hx0ge1 : (1:ℝ) ≤ x0 := hposimp x0 hx0 hf0pos
    let x3 : ℝ := -1
    let x2 : ℝ := x3 - (x0 - 1/2)
    have hdelta : 0 < x0 - 1/2 := by linarith
    have hx2ltx3 : x2 < x3 := by dsimp [x2]; linarith
    have hx3neg : x3 < 0 := by dsimp [x3]; norm_num
    have hx2neg : x2 < 0 := by linarith
    have hfx3 : f x3 = (1:ℝ)/2 := by dsimp [x3]; rw [hfneg (-1) (by norm_num), pow_neg_one]
    have hfx2 : f x2 = (2:ℝ)^x2 := hfneg x2 hx2neg
    have hfx2lt3 : f x2 < f x3 := by
      rw [hfx2, hfx3]
      have h := two_pow_lt_two_pow (by dsimp [x3] at hx2ltx3 ⊢; exact hx2ltx3)
      rw [pow_neg_one] at h
      exact h
    have hfx3ltx0 : f x3 ≤ f x0 := by rw [hfx3]; linarith
    have hsub2 : D1 f x3 ⊆ D1 f x2 := hcond1 x2 x3 (le_of_lt hfx2lt3)
    let dd : ℝ := x0 - x3
    have hddmem3 : dd ∈ D1 f x3 := by
      simp only [D1, Set.mem_ofPred_eq]
      have hsum : x3 + dd = x0 := by dsimp [dd]; ring
      rw [hsum, hfx3]
      linarith
    have hddmem2 : dd ∈ D1 f x2 := hsub2 hddmem3
    simp only [D1, Set.mem_ofPred_eq] at hddmem2
    have hsum2 : x2 + dd = (1:ℝ)/2 := by dsimp [x2, dd, x3]; ring
    rw [hsum2] at hddmem2
    have hfhalfpos : 0 < f ((1:ℝ)/2) := by
      have h2x2pos : 0 < (2:ℝ)^x2 := Real.rpow_pos_of_pos (by norm_num) x2
      linarith
    have : (1:ℝ) ≤ (1:ℝ)/2 := hposimp ((1:ℝ)/2) (by norm_num) hfhalfpos
    norm_num at this
  intro x0 hx0 d hdpos
  let x4 : ℝ := -d - 1
  have hx4neg : x4 < 0 := by dsimp [x4]; linarith
  have hx4sum : x4 + d = -1 := by dsimp [x4]; ring
  have hdmem4 : d ∈ D1 f x4 := by
    simp only [D1, Set.mem_ofPred_eq]
    rw [hx4sum, hfneg (-1) (by norm_num), hfneg x4 hx4neg, pow_neg_one]
    have h := two_pow_lt_two_pow (by linarith : x4 < -1)
    rw [pow_neg_one] at h
    exact h
  have hfx0nonpos : f x0 ≤ 0 := hnonpos x0 hx0
  have hfx4pos : 0 < f x4 := by rw [hfneg x4 hx4neg]; positivity
  have hsub4 : D1 f x4 ⊆ D1 f x0 := hcond1 x0 x4 (by linarith)
  have hdmem0 : d ∈ D1 f x0 := hsub4 hdmem4
  simp only [D1, Set.mem_ofPred_eq] at hdmem0
  exact hdmem0
