import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-
  2026 北京卷 第15题（原卷完整结论）
  f(x)=|x²−cos x−c²|。四个结论①②③④全部正确。
-/
noncomputable def g15 (x : ℝ) : ℝ := x ^ 2 - Real.cos x
noncomputable def f15 (x c : ℝ) : ℝ := |g15 x - c ^ 2|

lemma g15_even (x : ℝ) : g15 (-x) = g15 x := by
  simp [g15, Real.cos_neg, pow_two]

lemma f15_even (x c : ℝ) : f15 (-x) c = f15 x c := by
  rw [f15, f15, g15_even]

lemma f15_continuous (c : ℝ) : Continuous (fun x : ℝ => f15 x c) := by
  unfold f15 g15
  fun_prop

lemma g15_hasDerivAt (x : ℝ) : HasDerivAt g15 (2 * x + Real.sin x) x := by
  have hsq := (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hcos := (Real.hasDerivAt_cos x).neg
  have h := hsq.add hcos
  convert h using 1
  · ext y
    simp [g15, pow_two]
    ring
  · simp [id_eq]
    ring

lemma g15_strictMonoOn_Ioi : StrictMonoOn g15 (Set.Ioi (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · unfold g15
    fun_prop
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    rw [(g15_hasDerivAt x).deriv]
    have habs : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
    rw [abs_of_pos hx0] at habs
    have hge : -x ≤ Real.sin x := (abs_le.mp habs).1
    nlinarith

example (c : ℝ) : ∃ m M : ℝ, ∃ xm xM : ℝ,
    -1 < xm ∧ xm ≤ 1 ∧ f15 xm c = m ∧
      (∀ x : ℝ, -1 < x → x ≤ 1 → m ≤ f15 x c) ∧
    -1 < xM ∧ xM ≤ 1 ∧ f15 xM c = M ∧
      (∀ x : ℝ, -1 < x → x ≤ 1 → f15 x c ≤ M) := by
  let fix : ℝ → ℝ := fun x => if x = -1 then 1 else x
  have hc : ContinuousOn (fun x : ℝ => f15 x c) (Set.Icc (-1 : ℝ) 1) :=
    (f15_continuous c).continuousOn
  rcases isCompact_Icc.exists_isMinOn (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨-1, by norm_num⟩) hc with
    ⟨xm0, hxm0, hmin0⟩
  rcases isCompact_Icc.exists_isMaxOn (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨-1, by norm_num⟩) hc with
    ⟨xM0, hxM0, hmax0⟩
  have hfix_min : -1 < fix xm0 ∧ fix xm0 ≤ 1 ∧ f15 (fix xm0) c = f15 xm0 c := by
    by_cases h : xm0 = -1
    · simp [fix, h]
      rw [f15_even]
    · have hgt : -1 < xm0 := lt_of_le_of_ne' hxm0.1 h
      simp [fix, h, hgt, hxm0.2]
  have hfix_max : -1 < fix xM0 ∧ fix xM0 ≤ 1 ∧ f15 (fix xM0) c = f15 xM0 c := by
    by_cases h : xM0 = -1
    · simp [fix, h]
      rw [f15_even]
    · have hgt : -1 < xM0 := lt_of_le_of_ne' hxM0.1 h
      simp [fix, h, hgt, hxM0.2]
  refine ⟨f15 (fix xm0) c, f15 (fix xM0) c, fix xm0, fix xM0, ?_⟩
  refine ⟨hfix_min.1, hfix_min.2.1, rfl, ?_, hfix_max.1, hfix_max.2.1, rfl, ?_⟩
  · intro x hx1 hx2
    rw [hfix_min.2.2]
    exact hmin0 ⟨le_of_lt hx1, hx2⟩
  · intro x hx1 hx2
    rw [hfix_max.2.2]
    exact hmax0 ⟨le_of_lt hx1, hx2⟩

example : ∃ M xM : ℝ, -1 < xM ∧ xM ≤ 2 ∧ f15 xM 1 = M ∧
    ∀ x : ℝ, -1 < x → x ≤ 2 → f15 x 1 ≤ M := by
  let fix : ℝ → ℝ := fun x => if x = -1 then 1 else x
  have hc : ContinuousOn (fun x : ℝ => f15 x 1) (Set.Icc (-1 : ℝ) 2) :=
    (f15_continuous 1).continuousOn
  rcases isCompact_Icc.exists_isMaxOn (show (Set.Icc (-1 : ℝ) 2).Nonempty from ⟨-1, by norm_num⟩) hc with
    ⟨xM0, hxM0, hmax0⟩
  have hfix : -1 < fix xM0 ∧ fix xM0 ≤ 2 ∧ f15 (fix xM0) 1 = f15 xM0 1 := by
    by_cases h : xM0 = -1
    · simp [fix, h]
      rw [f15_even]
    · have hgt : -1 < xM0 := lt_of_le_of_ne' hxM0.1 h
      simp [fix, h, hgt, hxM0.2]
  refine ⟨f15 (fix xM0) 1, fix xM0, hfix.1, hfix.2.1, rfl, ?_⟩
  intro x hx1 hx2
  rw [hfix.2.2]
  exact hmax0 ⟨le_of_lt hx1, hx2⟩

lemma g15_zero : g15 0 = -1 := by
  simp [g15]

lemma g15_eq_neg_one_iff (x : ℝ) : g15 x = -1 ↔ x = 0 := by
  constructor
  · intro h
    unfold g15 at h
    have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
    have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x]
    nlinarith
  · intro h
    subst x
    exact g15_zero

lemma exists_pos_g15_eq (L : ℝ) (hL : -1 < L) :
    ∃ a : ℝ, 0 < a ∧ g15 a = L ∧ (∀ x : ℝ, 0 < x → g15 x = L → x = a) := by
  let M : ℝ := L + 3
  have hM0 : 0 ≤ M := by dsimp [M]; linarith
  have hcont : ContinuousOn g15 (Set.Icc (0 : ℝ) M) := by
    unfold g15
    fun_prop
  have hM_ge : L ≤ g15 M := by
    dsimp [M]
    have hcos : Real.cos (L + 3) ≤ 1 := Real.cos_le_one (L + 3)
    unfold g15
    nlinarith [sq_nonneg (L + 2)]
  have hmem : L ∈ Set.Icc (g15 0) (g15 M) := by
    constructor
    · rw [g15_zero]; linarith
    · exact hM_ge
  rcases (intermediate_value_Icc hM0 hcont hmem) with ⟨a, haIcc, hga⟩
  have ha0 : 0 < a := by
    have hne : a ≠ 0 := by
      intro h
      subst a
      rw [g15_zero] at hga
      linarith
    exact lt_of_le_of_ne' haIcc.1 hne
  refine ⟨a, ha0, hga, ?_⟩
  intro x hx hxg
  exact g15_strictMonoOn_Ioi.injOn hx ha0 (by rw [hxg, hga])

example : ∃ x1 x2 x3 : ℝ,
    f15 x1 0 = 1 ∧ f15 x2 0 = 1 ∧ f15 x3 0 = 1 ∧
    x1 < x2 ∧ x2 < x3 ∧
    ∀ x : ℝ, f15 x 0 = 1 → x = x1 ∨ x = x2 ∨ x = x3 := by
  rcases exists_pos_g15_eq 1 (by norm_num : (-1 : ℝ) < 1) with ⟨a, ha0, hga, huniq⟩
  refine ⟨-a, 0, a, ?_, ?_, ?_, by linarith, ha0, ?_⟩
  · simp [f15, g15_even, hga]
  · simp [f15, g15_zero]
  · simp [f15, hga]
  · intro x hx
    have hcases : g15 x = 1 ∨ g15 x = -1 := by
      unfold f15 at hx
      norm_num at hx
      exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx
    rcases hcases with hg1 | hgneg
    · by_cases hxpos : 0 < x
      · right; right
        exact huniq x hxpos hg1
      · have hxne : x ≠ 0 := by
          intro h
          subst x
          rw [g15_zero] at hg1
          norm_num at hg1
        have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hxne
        have hnegpos : 0 < -x := by linarith
        have hgnegx : g15 (-x) = 1 := by rw [g15_even]; exact hg1
        have hxa : -x = a := huniq (-x) hnegpos hgnegx
        left
        linarith
    · right; left
      exact (g15_eq_neg_one_iff x).mp hgneg

example (c : ℝ) (hc : 0 < c) : ∃ x1 x2 x3 x4 : ℝ,
    x1 < x2 ∧ x2 < x3 ∧ x3 < x4 ∧
    f15 x1 c = c ∧ f15 x2 c = c ∧ f15 x3 c = c ∧ f15 x4 c = c ∧
    ∀ x : ℝ, f15 x c = c → x = x1 ∨ x = x2 ∨ x = x3 ∨ x = x4 := by
  let L1 : ℝ := c ^ 2 - c
  let L2 : ℝ := c ^ 2 + c
  have hL1 : -1 < L1 := by
    dsimp [L1]
    nlinarith [sq_nonneg (c - 1 / 2)]
  have hL2 : -1 < L2 := by
    dsimp [L2]
    nlinarith [sq_nonneg c]
  have hL12 : L1 < L2 := by dsimp [L1, L2]; linarith
  rcases exists_pos_g15_eq L1 hL1 with ⟨a1, ha1, hga1, huniq1⟩
  rcases exists_pos_g15_eq L2 hL2 with ⟨a2, ha2, hga2, huniq2⟩
  have ha12 : a1 < a2 := by
    by_contra hnot
    have hle : a2 ≤ a1 := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hmono := g15_strictMonoOn_Ioi ha2 ha1 hlt
      rw [hga2, hga1] at hmono
      linarith
    · subst a2
      rw [hga1] at hga2
      linarith
  refine ⟨-a2, -a1, a1, a2, by linarith, by linarith, ha12, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f15, g15_even, hga2]
    dsimp [L2]
    rw [abs_of_pos (by linarith : 0 < c ^ 2 + c - c ^ 2)]
    ring
  · rw [f15, g15_even, hga1]
    dsimp [L1]
    rw [abs_of_nonpos (by linarith : c ^ 2 - c - c ^ 2 ≤ 0)]
    ring
  · rw [f15, hga1]
    dsimp [L1]
    rw [abs_of_nonpos (by linarith : c ^ 2 - c - c ^ 2 ≤ 0)]
    ring
  · rw [f15, hga2]
    dsimp [L2]
    rw [abs_of_pos (by linarith : 0 < c ^ 2 + c - c ^ 2)]
    ring
  · intro x hx
    have hcases : g15 x = c ^ 2 + c ∨ g15 x = c ^ 2 - c := by
      unfold f15 at hx
      have h := (abs_eq (le_of_lt hc)).mp hx
      rcases h with h | h
      · left; linarith
      · right; linarith
    rcases hcases with hg2 | hg1
    · by_cases hxpos : 0 < x
      · right; right; right
        exact huniq2 x hxpos hg2
      · have hxne : x ≠ 0 := by
          intro h
          subst x
          rw [g15_zero] at hg2
          nlinarith [sq_nonneg c]
        have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hxne
        have hgnegx : g15 (-x) = L2 := by rw [g15_even]; dsimp [L2]; exact hg2
        have hxa : -x = a2 := huniq2 (-x) (by linarith) hgnegx
        left
        linarith
    · by_cases hxpos : 0 < x
      · right; right; left
        have hg1' : g15 x = L1 := by dsimp [L1]; exact hg1
        exact huniq1 x hxpos hg1'
      · have hxne : x ≠ 0 := by
          intro h
          subst x
          rw [g15_zero] at hg1
          nlinarith [sq_nonneg c]
        have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hxne
        have hgnegx : g15 (-x) = L1 := by rw [g15_even]; dsimp [L1]; exact hg1
        have hxa : -x = a1 := huniq1 (-x) (by linarith) hgnegx
        right; left
        linarith
