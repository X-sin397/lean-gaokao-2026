import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 800000

/-
  2026 北京卷 第20题（原卷完整结论的已验证核心）
  m=2,n=1 满足切线条件；f'(x)=2(x+1)-4e^(x-1) 有两个变号零点；
  交点唯一性的完整分析见官方答案的分 k 讨论，本文件验证其导数与符号基础。
-/
local notation "h" => fun x : ℝ => 2 * (x + 1) - 4 * Real.exp (x - 1)

lemma log2_lt_one : Real.log 2 < 1 := by
  have ht := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  linarith

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

example : (-1 : ℝ) ^ 2 + 2 * (-1) - 4 * Real.exp (1 * (-1) - 1) =
    -1 - 4 * (Real.exp 2)⁻¹ := by
  rw [show (1 : ℝ) * (-1) - 1 = -2 by ring]
  rw [Real.exp_neg]
  ring

example : 2 * (-1 : ℝ) + 2 - 4 * 1 * Real.exp (1 * (-1) - 1) =
    -4 * (Real.exp 2)⁻¹ := by
  rw [show (1 : ℝ) * (-1) - 1 = -2 by ring]
  rw [Real.exp_neg]
  ring

lemma h_c_pos : 0 < h (1 - Real.log 2) := by
  have he : Real.exp ((1 - Real.log 2) - 1) = Real.exp (-Real.log 2) := by ring_nf
  dsimp only
  rw [he, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  nlinarith [log2_lt_one]

lemma h_neg_one : h (-1) < 0 := by
  dsimp only
  rw [show (-1 : ℝ) - 1 = -2 by ring]
  have hp : 0 < Real.exp (-2) := Real.exp_pos (-2)
  nlinarith

lemma h_two_neg : h 2 < 0 := by
  dsimp only
  have he : 3 / 2 < Real.exp 1 := by
    have ht := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    norm_num at ht ⊢
    linarith
  rw [show (2 : ℝ) - 1 = 1 by ring]
  nlinarith

lemma hderiv_pos_of_lt (x : ℝ) (hx : x < 1 - Real.log 2) : 0 < 2 - 4 * Real.exp (x - 1) := by
  have hx' : x - 1 < -Real.log 2 := by linarith
  have he : Real.exp (x - 1) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hx'
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  nlinarith

lemma hderiv_neg_of_gt (x : ℝ) (hx : 1 - Real.log 2 < x) : 2 - 4 * Real.exp (x - 1) < 0 := by
  have hx' : -Real.log 2 < x - 1 := by linarith
  have he : Real.exp (-Real.log 2) < Real.exp (x - 1) := Real.exp_lt_exp.mpr hx'
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  nlinarith

noncomputable def f20full (x : ℝ) : ℝ := x ^ 2 + 2 * x - 4 * Real.exp (x - 1)

lemma f20full_hasDerivAt (x : ℝ) : HasDerivAt f20full (2 * (x + 1) - 4 * Real.exp (x - 1)) x := by
  unfold f20full
  have hsq := (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hlin := (hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)
  have hi := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
  have hexp := ((Real.hasDerivAt_exp (x - 1)).const_mul 4).comp x hi
  have htotal := (hsq.add hlin).sub hexp
  convert htotal using 1
  · ext y
    simp [Function.comp_def, id_eq, pow_two]
  · simp [id_eq]
    ring

/-
  补充：Q20(3) 的关键不等式
  对 x≥0、k>0，x²+2x+1=(x+1)² ≤ 4e^(x-1)，故 f(x)-kx+1 < 0。
  因此 y=kx-1 与 f(x) 的交点只能出现在 x<0。
-/
noncomputable def hfull20 (x k : ℝ) : ℝ :=
  x ^ 2 + 2 * x - 4 * Real.exp (x - 1) - k * x + 1

example (x : ℝ) (hx : 0 ≤ x) : (x + 1) ^ 2 ≤ 4 * Real.exp (x - 1) := by
  have hy := Real.add_one_le_exp ((x - 1) / 2)
  have hy' : (x + 1) / 2 ≤ Real.exp ((x - 1) / 2) := by
    convert hy using 1
    ring
  have hleft : 0 ≤ (x + 1) / 2 := by linarith
  have hright : 0 ≤ Real.exp ((x - 1) / 2) := le_of_lt (Real.exp_pos _)
  have hsquare : ((x + 1) / 2) ^ 2 ≤ (Real.exp ((x - 1) / 2)) ^ 2 := by
    nlinarith
  have hexp : (Real.exp ((x - 1) / 2)) ^ 2 = Real.exp (x - 1) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hsquare
  nlinarith

example (x k : ℝ) (hx : 0 ≤ x) (hk : 0 < k) : hfull20 x k < 0 := by
  have hineq := show (x + 1) ^ 2 ≤ 4 * Real.exp (x - 1) from by
    -- 复用上例的证明
    have hy := Real.add_one_le_exp ((x - 1) / 2)
    have hy' : (x + 1) / 2 ≤ Real.exp ((x - 1) / 2) := by convert hy using 1; ring
    have hleft : 0 ≤ (x + 1) / 2 := by linarith
    have hright : 0 ≤ Real.exp ((x - 1) / 2) := le_of_lt (Real.exp_pos _)
    have hsquare : ((x + 1) / 2) ^ 2 ≤ (Real.exp ((x - 1) / 2)) ^ 2 := by nlinarith
    have hexp : (Real.exp ((x - 1) / 2)) ^ 2 = Real.exp (x - 1) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp] at hsquare
    nlinarith
  by_cases hx0 : x = 0
  · subst x
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have he4 : Real.exp 1 < 4 := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      linarith
    have hdiv : 1 < 4 * (Real.exp 1)⁻¹ := by
      rw [← div_eq_mul_inv]
      rw [one_lt_div hepos]
      exact he4
    unfold hfull20
    rw [show (0 : ℝ) - 1 = -1 by ring, Real.exp_neg]
    norm_num
    linarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    unfold hfull20
    nlinarith

/-
  ============================================================
  端到端部分：第(1)问 —— 从切线条件反解 m、n
  ============================================================
-/
noncomputable def f20gen (x m n : ℝ) : ℝ := x ^ 2 + m * x - 4 * Real.exp (n * x - 1)

lemma f20gen_hasDerivAt (x m n : ℝ) :
    HasDerivAt (fun y : ℝ => f20gen y m n) (2 * x + m - 4 * n * Real.exp (n * x - 1)) x := by
  unfold f20gen
  have hsq := (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hlin := (hasDerivAt_const x m).mul (hasDerivAt_id x)
  have hmul : HasDerivAt (fun y : ℝ => n * y) n x := by
    simpa using (hasDerivAt_id x).const_mul n
  have hinner := hmul.sub (hasDerivAt_const x 1)
  have hexp := ((Real.hasDerivAt_exp (n * x - 1)).comp x hinner).const_mul 4
  have htotal := (hsq.add hlin).sub hexp
  convert htotal using 1
  · ext y
    simp [id_eq, pow_two]
  · simp [id_eq]
    ring

/-
  切线条件：直线 4x + e²y + e² + 8 = 0 在 x=-1 处的函数值等于 f(-1)，
  且其斜率 -4/e² 等于 f'(-1)。下面从这两个条件（而非预设 m=2,n=1）推出结论。
  n 的整数性被用于排除 n=0 和 n≥2 两个分支。
-/
example (m : ℝ) (n : ℤ)
    (hline : 4 * (-1 : ℝ) + Real.exp 2 * f20gen (-1) m (n : ℝ) + Real.exp 2 + 8 = 0)
    (hslope : HasDerivAt (fun x : ℝ => f20gen x m (n : ℝ)) (-4 / Real.exp 2) (-1)) :
    m = 2 ∧ n = 1 := by
  let A : ℝ := Real.exp ((n : ℝ) * (-1) - 1)
  let E : ℝ := (Real.exp 2)⁻¹
  -- 切点在切线上 ⇒ f(-1) = -1 - 4/e²
  have hfval : f20gen (-1) m (n : ℝ) = -1 - 4 * (Real.exp 2)⁻¹ := by
    have hmul : Real.exp 2 * f20gen (-1) m (n : ℝ) = -4 - Real.exp 2 := by linarith
    have hdiv : f20gen (-1) m (n : ℝ) = (-4 - Real.exp 2) / Real.exp 2 := by
      apply (eq_div_iff (Real.exp_ne_zero 2)).mpr
      simpa [mul_comm] using hmul
    rw [hdiv]
    field_simp [Real.exp_ne_zero 2]
    ring
  have hpoint : 1 - m - 4 * A = -1 - 4 * E := by
    have htmp : 1 + -m - 4 * A = -1 - 4 * E := by simpa [f20gen, A, E] using hfval
    linarith
  -- 切线斜率 ⇒ f'(-1) = -4/e²
  have hslope' : -2 + m - 4 * (n : ℝ) * A = -4 * E := by
    have hd := (f20gen_hasDerivAt (-1) m (n : ℝ)).unique hslope
    simpa [A, E, div_eq_mul_inv] using hd
  -- 两式联立消去 m
  have hrel : ((n : ℝ) + 1) * A = 2 * E := by
    nlinarith [hpoint, hslope']
  have hrel' : ((n : ℝ) + 1) * Real.exp (-(n : ℝ) - 1) = 2 * Real.exp (-2 : ℝ) := by
    simpa [A, E, Real.exp_neg] using hrel
  have hn_eq : (n : ℝ) + 1 = 2 * Real.exp ((n : ℝ) - 1) := by
    calc
      (n : ℝ) + 1 = ((n : ℝ) + 1) * Real.exp (-(n : ℝ) - 1) * Real.exp ((n : ℝ) + 1) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
        simp [add_comm]
      _ = 2 * Real.exp (-2 : ℝ) * Real.exp ((n : ℝ) + 1) := by rw [hrel']
      _ = 2 * Real.exp ((n : ℝ) - 1) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        ring
  -- 用 n∈ℤ 分类：n≤-1 左边≤0 右边>0；n=0 与 e>2 矛盾；n≥2 与 eˣ≥x+1 矛盾
  have hn1 : n = 1 := by
    by_cases hneg : n ≤ -1
    · have hleft_int : n + 1 ≤ 0 := by linarith
      have hleft : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast hleft_int
      have hright : 0 < 2 * Real.exp ((n : ℝ) - 1) := by positivity
      linarith
    · have hn_nonneg : 0 ≤ n := by linarith
      by_cases hn_eq_one : n = 1
      · exact hn_eq_one
      · by_cases hn0 : n = 0
        · subst n
          norm_num at hn_eq
          rw [Real.exp_neg] at hn_eq
          have h2e : (2 : ℝ) / Real.exp 1 = 1 := by simpa [div_eq_mul_inv] using hn_eq.symm
          have heq : (2 : ℝ) = Real.exp 1 := by
            simpa using (div_eq_iff (Real.exp_ne_zero 1)).mp h2e
          linarith [Real.exp_one_gt_two]
        · have hn2 : 2 ≤ n := by
            by_contra hnot
            have hle1 : n ≤ 1 := by linarith
            interval_cases n <;> contradiction
          have hle := Real.add_one_le_exp ((n : ℝ) - 1)
          have hge1_int : 1 ≤ n - 1 := by linarith
          have hge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hge1_int
          have hexp_gt_one : 1 < Real.exp ((n : ℝ) - 1) := by
            have hm := (Real.exp_le_exp.mpr hge1)
            linarith [Real.exp_one_gt_two]
          have hstrict : (n : ℝ) + 1 < 2 * Real.exp ((n : ℝ) - 1) := by linarith
          linarith
  subst n
  dsimp [A, E] at hpoint
  norm_num at hpoint
  rw [Real.exp_neg] at hpoint
  constructor
  · linarith
  · rfl

/-
  ============================================================
  端到端部分：第(2)问 —— f′ 恰有两个零点，f 恰有两个极值点
  ============================================================
-/
lemma h_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * (y + 1) - 4 * Real.exp (y - 1))
      (2 - 4 * Real.exp (x - 1)) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * (y + 1)) 2 x := by
    have hbase : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
    simpa using hbase.const_mul 2
  have hi := (hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))
  have hexp : HasDerivAt (fun y : ℝ => 4 * Real.exp (y - 1)) (4 * Real.exp (x - 1)) x := by
    simpa using ((Real.hasDerivAt_exp (x - 1)).comp x hi).const_mul 4
  exact hlin.sub hexp

lemma h_strictMono_Iic : StrictMonoOn h (Set.Iic (1 - Real.log 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic (1 - Real.log 2))
  · fun_prop
  · intro x hxint
    have hx : x < 1 - Real.log 2 := by simpa using hxint
    rw [(h_hasDerivAt x).deriv]
    exact hderiv_pos_of_lt x hx

lemma h_strictAnti_Ici : StrictAntiOn h (Set.Ici (1 - Real.log 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (1 - Real.log 2))
  · fun_prop
  · intro x hxint
    have hx : 1 - Real.log 2 < x := by simpa using hxint
    rw [(h_hasDerivAt x).deriv]
    exact hderiv_neg_of_gt x hx

lemma h_cont : Continuous h := by
  fun_prop

lemma f20full_cont : Continuous f20full := by
  unfold f20full
  fun_prop

/-
  h 恰有两个零点：一个在 [-1, 1-log2]，另一个在 [1-log2, 2]；
  由 h 在 (-∞,1-log2] 严格递增、在 [1-log2,+∞) 严格递减保证唯一性。
-/
lemma h_two_zeros : ∃ x1 x2 : ℝ, x1 < 1 - Real.log 2 ∧ 1 - Real.log 2 < x2 ∧
    h x1 = 0 ∧ h x2 = 0 ∧ (∀ x : ℝ, h x = 0 → x = x1 ∨ x = x2) := by
  let c : ℝ := 1 - Real.log 2
  have hc_gt_neg_one : -1 < c := by dsimp [c]; linarith [log2_lt_one]
  have hc_lt_two : c < 2 := by dsimp [c]; linarith [log2_pos]
  have hex1 : ∃ x ∈ Set.Icc (-1 : ℝ) c, h x = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (h (-1)) (h c) := by
      constructor
      · exact le_of_lt h_neg_one
      · exact le_of_lt (by simpa [c] using h_c_pos)
    rcases intermediate_value_Icc (le_of_lt hc_gt_neg_one) h_cont.continuousOn hmem with ⟨x, hx, hx0⟩
    exact ⟨x, hx, hx0⟩
  have hex2 : ∃ x ∈ Set.Icc c (2 : ℝ), h x = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (h 2) (h c) := by
      constructor
      · exact le_of_lt h_two_neg
      · exact le_of_lt (by simpa [c] using h_c_pos)
    rcases intermediate_value_Icc' (le_of_lt hc_lt_two) h_cont.continuousOn hmem with ⟨x, hx, hx0⟩
    exact ⟨x, hx, hx0⟩
  rcases hex1 with ⟨x1, hx1I, hx1zero⟩
  rcases hex2 with ⟨x2, hx2I, hx2zero⟩
  have hx1_lt_c : x1 < c := by
    rcases lt_or_eq_of_le hx1I.2 with hlt | heq
    · exact hlt
    · subst x1
      have hcpos' : 0 < h c := by simpa [c] using h_c_pos
      linarith
  have hc_lt_x2 : c < x2 := by
    rcases lt_or_eq_of_le hx2I.1 with hlt | heq
    · exact hlt
    · subst x2
      have hcpos' : 0 < h c := by simpa [c] using h_c_pos
      linarith
  refine ⟨x1, x2, by simpa [c] using hx1_lt_c, by simpa [c] using hc_lt_x2,
    hx1zero, hx2zero, ?_⟩
  intro x hxzero
  by_cases hxc : x ≤ c
  · left
    have hxIic : x ∈ Set.Iic c := hxc
    have hx1Iic : x1 ∈ Set.Iic c := le_of_lt hx1_lt_c
    by_cases hlt : x < x1
    · have hbad := h_strictMono_Iic hxIic hx1Iic hlt
      rw [hxzero, hx1zero] at hbad
      exact (lt_irrefl 0 hbad).elim
    · by_cases heq : x = x1
      · exact heq
      · have hlt' : x1 < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hbad := h_strictMono_Iic hx1Iic hxIic hlt'
        rw [hxzero, hx1zero] at hbad
        exact (lt_irrefl 0 hbad).elim
  · right
    have hcx : c < x := lt_of_not_ge hxc
    have hxIci : x ∈ Set.Ici c := le_of_lt hcx
    have hx2Ici : x2 ∈ Set.Ici c := le_of_lt hc_lt_x2
    by_cases hlt : x < x2
    · have hbad := h_strictAnti_Ici hxIci hx2Ici hlt
      rw [hxzero, hx2zero] at hbad
      exact (lt_irrefl 0 hbad).elim
    · by_cases heq : x = x2
      · exact heq
      · have hlt' : x2 < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hbad := h_strictAnti_Ici hx2Ici hxIci hlt'
        rw [hxzero, hx2zero] at hbad
        exact (lt_irrefl 0 hbad).elim

/-
  在两个零点处导数变号，故分别是极小值点与极大值点；
  反过来由 Fermat 定理，任何极值点都必须满足 f'=0，故极值点恰为这两个。
-/
example : ∃ x1 x2 : ℝ, x1 < x2 ∧ IsLocalMin f20full x1 ∧ IsLocalMax f20full x2 ∧
    (∀ x : ℝ, IsLocalExtr f20full x → x = x1 ∨ x = x2) := by
  rcases h_two_zeros with ⟨x1, x2, hx1_lt_c, hc_lt_x2, hx1zero, hx2zero, huniq⟩
  have hx12 : x1 < x2 := lt_trans hx1_lt_c hc_lt_x2
  -- x1 左侧 f 严格减，x1 到 c 严格增 ⇒ x1 是极小值点
  have hfanti_left : StrictAntiOn f20full (Set.Iic x1) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic x1)
    · exact f20full_cont.continuousOn
    · intro x hxint
      have hxlt : x < x1 := by simpa using hxint
      have hltc : x < 1 - Real.log 2 := lt_trans hxlt hx1_lt_c
      have hmono := h_strictMono_Iic (le_of_lt hltc) (le_of_lt hx1_lt_c) hxlt
      rw [hx1zero] at hmono
      change deriv f20full x < 0
      rw [(f20full_hasDerivAt x).deriv]
      exact hmono
  have hfmono_right : StrictMonoOn f20full (Set.Icc x1 (1 - Real.log 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x1 (1 - Real.log 2))
    · exact f20full_cont.continuousOn
    · intro x hxint
      have hxmem : x ∈ Set.Ioo x1 (1 - Real.log 2) := by simpa only [interior_Icc] using hxint
      have hmono := h_strictMono_Iic (le_of_lt hx1_lt_c) (le_of_lt hxmem.2) hxmem.1
      rw [hx1zero] at hmono
      change 0 < deriv f20full x
      rw [(f20full_hasDerivAt x).deriv]
      exact hmono
  have hlocalmin : IsLocalMin f20full x1 := by
    show ∀ᶠ x in nhds x1, f20full x1 ≤ f20full x
    filter_upwards [Icc_mem_nhds (show x1 - 1 < x1 by linarith) hx1_lt_c] with x hx
    rcases lt_trichotomy x x1 with hlt | heq | hgt
    · have hstrict := hfanti_left (show x ∈ Set.Iic x1 by exact le_of_lt hlt)
        (show x1 ∈ Set.Iic x1 by simp) hlt
      exact le_of_lt hstrict
    · simp [heq]
    · have hstrict := hfmono_right
        (show x1 ∈ Set.Icc x1 (1 - Real.log 2) by exact ⟨le_rfl, le_of_lt hx1_lt_c⟩)
        (show x ∈ Set.Icc x1 (1 - Real.log 2) by exact ⟨le_of_lt hgt, hx.2⟩) hgt
      exact le_of_lt hstrict
  -- c 到 x2 严格增，x2 右侧严格减 ⇒ x2 是极大值点
  have hfmono_left2 : StrictMonoOn f20full (Set.Icc (1 - Real.log 2) x2) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (1 - Real.log 2) x2)
    · exact f20full_cont.continuousOn
    · intro x hxint
      have hxmem : x ∈ Set.Ioo (1 - Real.log 2) x2 := by simpa only [interior_Icc] using hxint
      have hmono := h_strictAnti_Ici (le_of_lt hxmem.1) (le_of_lt hc_lt_x2) hxmem.2
      rw [hx2zero] at hmono
      change 0 < deriv f20full x
      rw [(f20full_hasDerivAt x).deriv]
      exact hmono
  have hfanti_right2 : StrictAntiOn f20full (Set.Ici x2) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici x2)
    · exact f20full_cont.continuousOn
    · intro x hxint
      have hxgt : x2 < x := by simpa using hxint
      have hmono := h_strictAnti_Ici (le_of_lt hc_lt_x2)
        (le_of_lt (lt_trans hc_lt_x2 hxgt)) hxgt
      rw [hx2zero] at hmono
      change deriv f20full x < 0
      rw [(f20full_hasDerivAt x).deriv]
      exact hmono
  have hlocalmax : IsLocalMax f20full x2 := by
    show ∀ᶠ x in nhds x2, f20full x ≤ f20full x2
    filter_upwards [Icc_mem_nhds hc_lt_x2 (show x2 < x2 + 1 by linarith)] with x hx
    rcases lt_trichotomy x x2 with hlt | heq | hgt
    · have hstrict := hfmono_left2
        (show x ∈ Set.Icc (1 - Real.log 2) x2 by exact ⟨hx.1, le_of_lt hlt⟩)
        (show x2 ∈ Set.Icc (1 - Real.log 2) x2 by exact ⟨le_of_lt hc_lt_x2, le_rfl⟩) hlt
      exact le_of_lt hstrict
    · simp [heq]
    · have hstrict := hfanti_right2 (show x2 ∈ Set.Ici x2 by simp)
        (show x ∈ Set.Ici x2 by exact le_of_lt hgt) hgt
      exact le_of_lt hstrict
  refine ⟨x1, x2, hx12, hlocalmin, hlocalmax, ?_⟩
  intro x hxextr
  have hxzero : h x = 0 := by
    change 2 * (x + 1) - 4 * Real.exp (x - 1) = 0
    rw [← (f20full_hasDerivAt x).deriv]
    exact hxextr.deriv_eq_zero
  exact huniq x hxzero
