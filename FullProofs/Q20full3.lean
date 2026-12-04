import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 800000

/-
  第20题(3)：对 k>0，y=kx-1 与 f(x)=x²+2x-4e^(x-1) 恰有一个交点。
  记 H_k(x)=f(x)-kx+1；H'_k(x)=P_k(x)=2x+2-k-4e^(x-1)。
  先证 P_k 在 (-∞,0] 严格递增，再分 P_k(0)≤0 / >0 讨论。
-/

noncomputable def H20 (x k : ℝ) : ℝ := x ^ 2 + 2 * x - 4 * Real.exp (x - 1) - k * x + 1
noncomputable def P20 (x k : ℝ) : ℝ := 2 * x + 2 - k - 4 * Real.exp (x - 1)

lemma H20_hasDerivAt (x k : ℝ) : HasDerivAt (fun y : ℝ => H20 y k) (P20 x k) x := by
  unfold H20 P20
  have hsq := (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hlin := (hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)
  have hi := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
  have hexp := ((Real.hasDerivAt_exp (x - 1)).const_mul 4).comp x hi
  have hk := (hasDerivAt_const x k).mul (hasDerivAt_id x)
  have htotal := (((hsq.add hlin).sub hexp).sub hk).add (hasDerivAt_const x 1)
  convert htotal using 1
  · ext y
    simp [Function.comp_def, id_eq, pow_two]
  · simp [id_eq]
    ring

lemma P20_hasDerivAt (x k : ℝ) : HasDerivAt (fun y : ℝ => P20 y k) (2 - 4 * Real.exp (x - 1)) x := by
  unfold P20
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 := h1.add_const (2 - k)
  have hi := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
  have hexp := ((Real.hasDerivAt_exp (x - 1)).const_mul 4).comp x hi
  convert h2.sub hexp using 1
  · ext y
    simp [Function.comp_def, id_eq]
    ring
  · ring

lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  rw [Real.exp_neg]
  have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) h2
  simpa [one_div] using h

lemma P20_strictMono_Iic (k : ℝ) : StrictMonoOn (fun x : ℝ => P20 x k) (Set.Iic 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic 0)
  · unfold P20
    fun_prop
  · intro x hxint
    have hx : x < 0 := by simpa using hxint
    rw [(P20_hasDerivAt x k).deriv]
    have hlt : Real.exp (x - 1) < Real.exp (-1 : ℝ) := by
      apply Real.exp_lt_exp.mpr
      linarith
    linarith [exp_neg_one_lt_half]

lemma H20_neg_four_pos (k : ℝ) (hk : 0 < k) : 0 < H20 (-4) k := by
  have he : Real.exp (-5 : ℝ) < 1 := by
    simp [Real.exp_lt_one_iff]
  unfold H20
  rw [show (-4 : ℝ) - 1 = -5 by ring]
  nlinarith [Real.exp_pos (-5)]

lemma H20_zero_neg (k : ℝ) : H20 0 k < 0 := by
  have he4 : Real.exp 1 < 4 := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hdiv : 1 < 4 * (Real.exp 1)⁻¹ := by
    rw [← div_eq_mul_inv]
    rw [one_lt_div hepos]
    exact he4
  unfold H20
  rw [show (0 : ℝ) - 1 = -1 by ring, Real.exp_neg]
  norm_num
  linarith

lemma P20_neg_one_neg (k : ℝ) (hk : 0 < k) : P20 (-1) k < 0 := by
  unfold P20
  rw [show (-1 : ℝ) - 1 = -2 by ring]
  nlinarith [Real.exp_pos (-2)]

example (k : ℝ) (hk : 0 < k) : ∃! x : ℝ, H20 x k = 0 := by
  let P := fun x : ℝ => P20 x k
  let H := fun x : ℝ => H20 x k
  have hPmono : StrictMonoOn P (Set.Iic 0) := P20_strictMono_Iic k
  have hHcont : Continuous H := by
    unfold H H20
    fun_prop
  by_cases hP0 : P 0 ≤ 0
  · have hHanti : StrictAntiOn H (Set.Iic 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic 0)
      · exact hHcont.continuousOn
      · intro x hxint
        have hx : x < 0 := by simpa using hxint
        have hp_lt : P x < P 0 := hPmono (le_of_lt hx) (by norm_num) hx
        have hder := (H20_hasDerivAt x k).deriv
        change deriv H x < 0
        rw [show deriv H x = P x by simpa [H, P] using hder]
        linarith
    have hex : ∃ x ∈ Set.Icc (-4 : ℝ) 0, H x = 0 := by
      have hmem : (0 : ℝ) ∈ Set.Icc (H 0) (H (-4)) := by
        constructor
        · exact le_of_lt (H20_zero_neg k)
        · exact le_of_lt (H20_neg_four_pos k hk)
      rcases (intermediate_value_Icc' (by norm_num : (-4 : ℝ) ≤ 0) hHcont.continuousOn hmem) with
        ⟨x, hx, hxH⟩
      exact ⟨x, hx, hxH⟩
    rcases hex with ⟨x0, hx0I, hx0H⟩
    refine ⟨x0, hx0H, ?_⟩
    intro y hy
    have hyI : y ∈ Set.Iic (0 : ℝ) := by
      -- x≥0 时 H<0，故 y<0
      by_contra hnot
      have hylt : ¬ y < 0 := by intro hylt; exact hnot (le_of_lt hylt)
      have hy0 : 0 ≤ y := le_of_not_gt hylt
      have hneg : H y < 0 := by
        -- 复用非负区间不等式
        have hineq : (y + 1) ^ 2 ≤ 4 * Real.exp (y - 1) := by
          have hb := Real.add_one_le_exp ((y - 1) / 2)
          have hb' : (y + 1) / 2 ≤ Real.exp ((y - 1) / 2) := by
            rw [show (y + 1) / 2 = (y - 1) / 2 + 1 by ring]
            exact hb
          have hleft : 0 ≤ (y + 1) / 2 := by linarith
          have hright : 0 ≤ Real.exp ((y - 1) / 2) := le_of_lt (Real.exp_pos _)
          have hs : ((y + 1) / 2) ^ 2 ≤ (Real.exp ((y - 1) / 2)) ^ 2 := by nlinarith
          have he : (Real.exp ((y - 1) / 2)) ^ 2 = Real.exp (y - 1) := by
            rw [sq, ← Real.exp_add]
            congr 1
            ring
          rw [he] at hs
          nlinarith
        unfold H H20
        by_cases hyzero : y = 0
        · subst y
          exact H20_zero_neg k
        · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyzero)
          nlinarith
      change H y = 0 at hy
      change H y = 0 at hy
      change H y = 0 at hy
      rw [hy] at hneg
      exact (lt_irrefl 0 hneg).elim
    have hx0Iic : x0 ∈ Set.Iic (0 : ℝ) := hx0I.2
    change H y = 0 at hy
    exact hHanti.injOn hyI hx0Iic (by rw [hy, hx0H])
  · have hP0pos : 0 < P 0 := lt_of_not_ge hP0
    have hc_exists : ∃ c ∈ Set.Icc (-1 : ℝ) 0, P c = 0 := by
      have hmem : (0 : ℝ) ∈ Set.Icc (P (-1)) (P 0) := by
        constructor
        · exact le_of_lt (show P (-1) < 0 by simpa [P] using P20_neg_one_neg k hk)
        · exact le_of_lt hP0pos
      rcases (intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
          ((by unfold P P20; fun_prop : Continuous (fun x : ℝ => P x)).continuousOn) hmem) with ⟨c, hc, hcP⟩
      exact ⟨c, hc, hcP⟩
    rcases hc_exists with ⟨c, hcI, hcP⟩
    have hc_lt0 : c < 0 := by
      rcases lt_or_eq_of_le hcI.2 with hlt | heq
      · exact hlt
      · subst c
        rw [hcP] at hP0pos
        exact (lt_irrefl 0 hP0pos).elim
    have hHmono : StrictMonoOn H (Set.Icc c 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc c 0)
      · exact hHcont.continuousOn
      · intro x hxint
        have hx : x ∈ Set.Ioo c 0 := by simpa only [interior_Icc] using hxint
        have hp_gt : 0 < P x := by
          have := hPmono (le_of_lt hc_lt0) (le_of_lt hx.2) hx.1
          rwa [hcP] at this
        have hder := (H20_hasDerivAt x k).deriv
        change 0 < deriv H x
        rw [show deriv H x = P x by simpa [H, P] using hder]
        exact hp_gt
    have hcHneg : H c < 0 := by
      have hlt := hHmono (by exact ⟨le_rfl, le_of_lt hc_lt0⟩) (by exact ⟨le_of_lt hc_lt0, le_rfl⟩) hc_lt0
      have h0neg : H 0 < 0 := by
        change H20 0 k < 0
        exact H20_zero_neg k
      exact lt_trans hlt h0neg
    have hHanti : StrictAntiOn H (Set.Iic c) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic c)
      · exact hHcont.continuousOn
      · intro x hxint
        have hx : x < c := by simpa using hxint
        have hp_lt : P x < 0 := by
          have hxIic : x ∈ Set.Iic (0 : ℝ) := le_trans (le_of_lt hx) (le_of_lt hc_lt0)
          have hcIic : c ∈ Set.Iic (0 : ℝ) := le_of_lt hc_lt0
          have := hPmono hxIic hcIic hx
          rwa [hcP] at this
        have hder := (H20_hasDerivAt x k).deriv
        change deriv H x < 0
        rw [show deriv H x = P x by simpa [H, P] using hder]
        exact hp_lt
    have hex : ∃ x ∈ Set.Icc (-4 : ℝ) c, H x = 0 := by
      have hmem : (0 : ℝ) ∈ Set.Icc (H c) (H (-4)) := by
        constructor
        · exact le_of_lt hcHneg
        · exact le_of_lt (H20_neg_four_pos k hk)
      rcases (intermediate_value_Icc' (by linarith [hcI.1] : (-4 : ℝ) ≤ c) hHcont.continuousOn hmem) with
        ⟨x, hx, hxH⟩
      exact ⟨x, hx, hxH⟩
    rcases hex with ⟨x0, hx0I, hx0H⟩
    refine ⟨x0, hx0H, ?_⟩
    intro y hy
    by_cases hyc : y ≤ c
    · change H y = 0 at hy
      exact hHanti.injOn hyc hx0I.2 (by rw [hy, hx0H])
    · have hygt : c < y := lt_of_not_ge hyc
      by_cases hy0 : y ≤ 0
      · change H y = 0 at hy
        by_cases hy_eq0 : y = 0
        · subst y
          have h0neg : H 0 < 0 := by
            change H20 0 k < 0
            exact H20_zero_neg k
          rw [hy] at h0neg
          exact (lt_irrefl 0 h0neg).elim
        · have hy_lt0 : y < 0 := lt_of_le_of_ne hy0 hy_eq0
          have hlt0 := hHmono (by exact ⟨le_of_lt hygt, hy0⟩) (by exact ⟨le_of_lt hc_lt0, le_rfl⟩) hy_lt0
          have h0neg : H 0 < 0 := by
            change H20 0 k < 0
            exact H20_zero_neg k
          have hyNeg : H y < 0 := lt_trans hlt0 h0neg
          rw [hy] at hyNeg
          exact (lt_irrefl 0 hyNeg).elim
      · have hypos : 0 < y := lt_of_not_ge hy0
        have hneg : H y < 0 := by
          have hineq : (y + 1) ^ 2 ≤ 4 * Real.exp (y - 1) := by
            have hb := Real.add_one_le_exp ((y - 1) / 2)
            have hb' : (y + 1) / 2 ≤ Real.exp ((y - 1) / 2) := by
              rw [show (y + 1) / 2 = (y - 1) / 2 + 1 by ring]
              exact hb
            have hleft : 0 ≤ (y + 1) / 2 := by linarith
            have hright : 0 ≤ Real.exp ((y - 1) / 2) := le_of_lt (Real.exp_pos _)
            have hs : ((y + 1) / 2) ^ 2 ≤ (Real.exp ((y - 1) / 2)) ^ 2 := by nlinarith
            have he : (Real.exp ((y - 1) / 2)) ^ 2 = Real.exp (y - 1) := by
              rw [sq, ← Real.exp_add]
              congr 1
              ring
            rw [he] at hs
            nlinarith
          unfold H H20
          nlinarith
        change H y = 0 at hy
        rw [hy] at hneg
        exact (lt_irrefl 0 hneg).elim
