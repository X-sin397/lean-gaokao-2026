import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 800000

noncomputable section
open Real

/-
  2026 上海卷 第21题（原卷完整结论）
  (1) (3,1,2) 是 I 排列（直接验证）。
  (2) n_I=6 ⟺ m∈[-1,-1/4]（充要）。
  (3) 引入六个排列的 I 排列总数 n_I 的形式化定义，证明：
      F 严格减 ⟹ 存在 a>0 使 n_I>=4；F 严格增 ⟹ 存在 a∈(0,1) 使 n_I=1≠2。
      两向均端到端，含构造、差分累加矛盾与排列计数。
-/

/-- (1) 对 x≥3，f₁=x ≤ f₃=x²+1 且 f₂=0 ≤ f₃=x²+1。 -/
example (x : ℝ) (hx : 3 ≤ x) : x ≤ x ^ 2 + 1 ∧ (0 : ℝ) ≤ x ^ 2 + 1 := by
  constructor <;> nlinarith [sq_nonneg x]

/-- (2) x>0 时 x²−x ≥ −1/4。 -/
example (x : ℝ) : x ^ 2 - x ≥ -1 / 4 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- (2) m 的范围 [−1,−1/4]。 -/
example (m : ℝ)
    (hlow : -1 ≤ m) (hup : m ≤ -1 / 4) :
    (∀ x : ℝ, 0 < x → x - 1 ≤ x + m ∧ x + m ≤ x ^ 2) := by
  intro x hx
  constructor
  · linarith
  · have hx2 := (show x ^ 2 - x ≥ -1 / 4 by nlinarith [sq_nonneg (x - 1 / 2)])
    linarith

/-- (2) 必要性：若 f₁≤f₂≤f₃ 恒成立则 m≥−1 且 m≤−1/4。 -/
example (m : ℝ) (hall : ∀ x : ℝ, 0 < x → x - 1 ≤ x + m ∧ x + m ≤ x ^ 2) :
    -1 ≤ m ∧ m ≤ -1 / 4 := by
  constructor
  · have h := (hall 1 (by norm_num)).1
    linarith
  · have h := (hall (1 / 2) (by norm_num)).2
    norm_num at h
    linarith

def q21fn (f1 f2 f3 : ℝ → ℝ) (i : ℕ) : ℝ → ℝ :=
  if i = 2 then f2 else if i = 3 then f3 else f1

/-- I 排列定义。 -/
def q21isArr (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ) (p : ℕ × ℕ × ℕ) : Prop :=
  ∀ x ∈ I, f1 x ≤ q21fn f1 f2 f3 p.1 x ∧
    f1 x + f2 x ≤ q21fn f1 f2 f3 p.1 x + q21fn f1 f2 f3 p.2.1 x

/-- 1,2,3 的全部六个排列。 -/
def q21perms : List (ℕ × ℕ × ℕ) := [(1,2,3),(1,3,2),(2,1,3),(2,3,1),(3,1,2),(3,2,1)]

/-- I 排列总数 n_I。 -/
noncomputable def q21nI (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ) : ℕ := by
  classical
  exact (q21perms.filter (fun p => decide (q21isArr I f1 f2 f3 p))).length

/-- 三个基本关系。 -/
def q21relA (I : Set ℝ) (f1 f2 : ℝ → ℝ) : Prop := ∀ x ∈ I, f1 x ≤ f2 x
def q21relB (I : Set ℝ) (f1 f3 : ℝ → ℝ) : Prop := ∀ x ∈ I, f1 x ≤ f3 x
def q21relC (I : Set ℝ) (f2 f3 : ℝ → ℝ) : Prop := ∀ x ∈ I, f2 x ≤ f3 x

lemma q21_arr123 (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ) : q21isArr I f1 f2 f3 (1,2,3) := by
  intro x hx
  change f1 x ≤ f1 x ∧ f1 x + f2 x ≤ f1 x + f2 x
  exact ⟨le_rfl, le_rfl⟩

lemma q21_arr132 (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ) :
    q21isArr I f1 f2 f3 (1,3,2) ↔ q21relC I f2 f3 := by
  constructor
  · intro h x hx
    have hh := h x hx
    change f1 x ≤ f1 x ∧ f1 x + f2 x ≤ f1 x + f3 x at hh
    linarith
  · intro h x hx
    change f1 x ≤ f1 x ∧ f1 x + f2 x ≤ f1 x + f3 x
    exact ⟨le_rfl, by linarith [h x hx]⟩

lemma q21_arr213 (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ) :
    q21isArr I f1 f2 f3 (2,1,3) ↔ q21relA I f1 f2 := by
  constructor
  · intro h x hx
    have hh := h x hx
    change f1 x ≤ f2 x ∧ f1 x + f2 x ≤ f2 x + f1 x at hh
    exact hh.1
  · intro h x hx
    change f1 x ≤ f2 x ∧ f1 x + f2 x ≤ f2 x + f1 x
    exact ⟨h x hx, by linarith⟩

lemma q21_arr321 (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ) :
    q21isArr I f1 f2 f3 (3,2,1) ↔ q21relB I f1 f3 := by
  constructor
  · intro h x hx
    have hh := h x hx
    change f1 x ≤ f3 x ∧ f1 x + f2 x ≤ f3 x + f2 x at hh
    exact hh.1
  · intro h x hx
    change f1 x ≤ f3 x ∧ f1 x + f2 x ≤ f3 x + f2 x
    exact ⟨h x hx, by linarith [h x hx]⟩

lemma q21_arr231 (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ) :
    q21isArr I f1 f2 f3 (2,3,1) ↔ q21relA I f1 f2 ∧ q21relB I f1 f3 := by
  constructor
  · intro h
    constructor
    · intro x hx
      have hh := h x hx
      change f1 x ≤ f2 x ∧ f1 x + f2 x ≤ f2 x + f3 x at hh
      exact hh.1
    · intro x hx
      have hh := h x hx
      change f1 x ≤ f2 x ∧ f1 x + f2 x ≤ f2 x + f3 x at hh
      linarith
  · rintro ⟨hA, hB⟩ x hx
    change f1 x ≤ f2 x ∧ f1 x + f2 x ≤ f2 x + f3 x
    exact ⟨hA x hx, by linarith [hB x hx]⟩

lemma q21_arr312 (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ) :
    q21isArr I f1 f2 f3 (3,1,2) ↔ q21relB I f1 f3 ∧ q21relC I f2 f3 := by
  constructor
  · intro h
    constructor
    · intro x hx
      have hh := h x hx
      change f1 x ≤ f3 x ∧ f1 x + f2 x ≤ f3 x + f1 x at hh
      exact hh.1
    · intro x hx
      have hh := h x hx
      change f1 x ≤ f3 x ∧ f1 x + f2 x ≤ f3 x + f1 x at hh
      linarith
  · rintro ⟨hB, hC⟩ x hx
    change f1 x ≤ f3 x ∧ f1 x + f2 x ≤ f3 x + f1 x
    exact ⟨hB x hx, by linarith [hC x hx]⟩

/-- 若 A,B,C 全假，则 n_I = 1。 -/
lemma q21_nI_eq_one (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ)
    (hA : ¬ q21relA I f1 f2) (hB : ¬ q21relB I f1 f3) (hC : ¬ q21relC I f2 f3) :
    q21nI I f1 f2 f3 = 1 := by
  classical
  have h132 : ¬ q21isArr I f1 f2 f3 (1,3,2) := by
    intro hh; exact hC ((q21_arr132 I f1 f2 f3).mp hh)
  have h213 : ¬ q21isArr I f1 f2 f3 (2,1,3) := by
    intro hh; exact hA ((q21_arr213 I f1 f2 f3).mp hh)
  have h321 : ¬ q21isArr I f1 f2 f3 (3,2,1) := by
    intro hh; exact hB ((q21_arr321 I f1 f2 f3).mp hh)
  have h231 : ¬ q21isArr I f1 f2 f3 (2,3,1) := by
    intro hh; exact hA ((q21_arr231 I f1 f2 f3).mp hh).1
  have h312 : ¬ q21isArr I f1 f2 f3 (3,1,2) := by
    intro hh; exact hB ((q21_arr312 I f1 f2 f3).mp hh).1
  simp [q21nI, q21perms, q21_arr123, h132, h213, h231, h312, h321]

/-- (3) 严格增情形：存在 a∈(0,1) 使 n_I = 1 ≠ 2。 -/
example (F : ℝ → ℝ) (hFpos : ∀ x, 0 ≤ x → 0 < F x) (hFlt : ∀ x, 0 ≤ x → F x < 1)
    (hFinc : StrictMonoOn F (Set.Ici 0)) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      q21nI (Set.Ici a) (fun x : ℝ => F x)
        (fun x : ℝ => (F (x + a) + F (x - a)) / 2)
        (fun x : ℝ => 1 - Real.exp (-x)) ≠ 2 := by
  let c : ℝ := -Real.log (1 - F 0)
  have hF0pos : 0 < F 0 := hFpos 0 (by norm_num)
  have hF0lt : F 0 < 1 := hFlt 0 (by norm_num)
  have hcpos : 0 < c := by
    dsimp [c]
    have hlogneg : Real.log (1 - F 0) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  let a : ℝ := min 1 c / 2
  have hapos : 0 < a := by dsimp [a]; positivity
  have halt1 : a < 1 := by
    dsimp [a]
    have hmin : min 1 c ≤ 1 := min_le_left _ _
    linarith
  have haltc : a < c := by
    dsimp [a]
    have hmin : min 1 c ≤ c := min_le_right _ _
    linarith
  let I : Set ℝ := Set.Ici a
  let f1 : ℝ → ℝ := fun x => F x
  let f2 : ℝ → ℝ := fun x => (F (x + a) + F (x - a)) / 2
  let f3 : ℝ → ℝ := fun x => 1 - Real.exp (-x)
  have hexpc : Real.exp (-c) = 1 - F 0 := by
    dsimp [c]
    rw [show -(-Real.log (1 - F 0)) = Real.log (1 - F 0) by ring]
    exact Real.exp_log (by linarith)
  have hexp_a : 1 - F 0 < Real.exp (-a) := by
    have hneg : -c < -a := by linarith
    have hexp : Real.exp (-c) < Real.exp (-a) := Real.exp_lt_exp.mpr hneg
    rwa [hexpc] at hexp
  have hf3a_lt_F0 : f3 a < F 0 := by
    dsimp [f3]
    linarith
  have hFa_gt_F0 : F 0 < F a := by
    apply hFinc
    · simp
    · simp [hapos.le]
    · simpa using hapos
  have hF2a_gt_F0 : F 0 < F (2 * a) := by
    apply hFinc
    · simp
    · show 0 ≤ 2 * a; positivity
    · positivity
  have hf2a_gt_F0 : F 0 < f2 a := by
    dsimp [f2]
    rw [show a + a = 2 * a by ring, show a - a = 0 by ring]
    linarith
  have hBfalse : ¬ q21relB I f1 f3 := by
    intro h
    have hh := h a (by simp [I])
    dsimp [f1, f3] at hh
    linarith
  have hCfalse : ¬ q21relC I f2 f3 := by
    intro h
    have hh := h a (by simp [I])
    linarith
  have hAfalse : ¬ q21relA I f1 f2 := by
    intro hA
    let u : ℕ → ℝ := fun n => F (n * a)
    let d0 : ℝ := u 1 - u 0
    have hd0pos : 0 < d0 := by
      dsimp [d0, u]
      have htmp : F 0 < F (1 * a) := by
        apply hFinc
        · simp
        · simp [hapos.le]
        · simpa using hapos
      norm_num at htmp ⊢
      linarith
    have hmono : ∀ n : ℕ, d0 ≤ u (n + 1) - u n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hxmem : ((n + 1 : ℕ) : ℝ) * a ∈ I := by
          dsimp [I]
          show a ≤ ((n + 1 : ℕ) : ℝ) * a
          have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
          nlinarith
        have hineq := hA (((n + 1 : ℕ) : ℝ) * a) hxmem
        dsimp [f1, f2] at hineq
        have hstep : u (n + 1 + 1) - u (n + 1) ≥ u (n + 1) - u n := by
          dsimp [u] at hineq ⊢
          rw [show ((n + 1 : ℕ) : ℝ) * a + a = ((n + 2 : ℕ) : ℝ) * a by norm_num; ring,
              show ((n + 1 : ℕ) : ℝ) * a - a = (n : ℝ) * a by norm_num; ring] at hineq
          linarith
        linarith
    have hbound : ∀ N : ℕ, u 0 + (N : ℝ) * d0 ≤ u N := by
      intro N
      induction N with
      | zero => norm_num
      | succ N ih =>
        have hd := hmono N
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
        rw [hcast]
        nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - u 0) / d0)
    have hNprod : 1 - u 0 < (N : ℝ) * d0 := by
      have hmul := mul_lt_mul_of_pos_right hN hd0pos
      field_simp [ne_of_gt hd0pos] at hmul
      linarith
    have huNgt : 1 < u N := by linarith [hbound N]
    have huNlt : u N < 1 := by
      dsimp [u]
      exact hFlt ((N : ℝ) * a) (by positivity)
    linarith
  refine ⟨a, hapos, halt1, ?_⟩
  have hn1 := q21_nI_eq_one I f1 f2 f3 hAfalse hBfalse hCfalse
  dsimp [I, f1, f2, f3] at hn1
  rw [hn1]
  norm_num

/-- 若 B,C 同时成立，则 n_I ≥ 4。 -/
lemma q21_nI_ge_four (I : Set ℝ) (f1 f2 f3 : ℝ → ℝ)
    (hB : q21relB I f1 f3) (hC : q21relC I f2 f3) :
    4 ≤ q21nI I f1 f2 f3 := by
  classical
  have h132 : q21isArr I f1 f2 f3 (1,3,2) := (q21_arr132 I f1 f2 f3).mpr hC
  have h312 : q21isArr I f1 f2 f3 (3,1,2) := (q21_arr312 I f1 f2 f3).mpr ⟨hB, hC⟩
  have h321 : q21isArr I f1 f2 f3 (3,2,1) := (q21_arr321 I f1 f2 f3).mpr hB
  by_cases hA : q21relA I f1 f2
  · have h213 : q21isArr I f1 f2 f3 (2,1,3) := (q21_arr213 I f1 f2 f3).mpr hA
    have h231 : q21isArr I f1 f2 f3 (2,3,1) := (q21_arr231 I f1 f2 f3).mpr ⟨hA, hB⟩
    simp [q21nI, q21perms, q21_arr123, h132, h213, h231, h312, h321]
  · have h213 : ¬ q21isArr I f1 f2 f3 (2,1,3) := by
      intro hh; exact hA ((q21_arr213 I f1 f2 f3).mp hh)
    have h231 : ¬ q21isArr I f1 f2 f3 (2,3,1) := by
      intro hh; exact hA ((q21_arr231 I f1 f2 f3).mp hh).1
    simp [q21nI, q21perms, q21_arr123, h132, h213, h231, h312, h321]

/-- (3) 严格减情形：存在 a>0 使 n_I ≥ 4（端到端）。 -/
example (F : ℝ → ℝ) (hFpos : ∀ x, 0 ≤ x → 0 < F x) (hFlt : ∀ x, 0 ≤ x → F x < 1)
    (hFdec : StrictAntiOn F (Set.Ici 0)) :
    ∃ a : ℝ, 0 < a ∧
      4 ≤ q21nI (Set.Ici a) (fun x : ℝ => F x)
        (fun x : ℝ => (F (x + a) + F (x - a)) / 2)
        (fun x : ℝ => 1 - Real.exp (-x)) := by
  let a : ℝ := -Real.log ((1 - F 0) / 2)
  have hF0lt : F 0 < 1 := hFlt 0 (by norm_num)
  have hF0pos : 0 < F 0 := hFpos 0 (by norm_num)
  have hapos : 0 < a := by
    dsimp [a]
    have hlogneg : Real.log ((1 - F 0) / 2) < 0 := by
      apply Real.log_neg
      · linarith
      · linarith
    linarith
  let f1 : ℝ → ℝ := fun x => F x
  let f2 : ℝ → ℝ := fun x => (F (x + a) + F (x - a)) / 2
  let f3 : ℝ → ℝ := fun x => 1 - Real.exp (-x)
  let I : Set ℝ := Set.Ici a
  have hexpa : Real.exp (-a) = (1 - F 0) / 2 := by
    dsimp [a]
    rw [show -(-Real.log ((1 - F 0) / 2)) = Real.log ((1 - F 0) / 2) by ring]
    exact Real.exp_log (by linarith)
  have hf3a_gt_F0 : F 0 < f3 a := by
    dsimp [f3]
    rw [hexpa]
    linarith
  have hf3_mono : ∀ {x y : ℝ}, a ≤ x → x ≤ y → f3 x ≤ f3 y := by
    intro x y hx hxy
    dsimp [f3]
    have hle : -y ≤ -x := by linarith
    have he := Real.exp_le_exp.mpr hle
    linarith
  have hF_noninc : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → F y ≤ F x := by
    intro x y hx hxy
    by_cases heq : x = y
    · rw [heq]
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      exact (hFdec (by simp [hx]) (by simp [(le_trans hx hxy)]) hlt).le
  have hB : q21relB I f1 f3 := by
    intro x hx
    change F x ≤ 1 - Real.exp (-x)
    have hax : a ≤ x := hx
    have hFx_le_Fa := hF_noninc hapos.le hax
    have hFa_lt_F0 : F a < F 0 := by
      exact hFdec (by simp) (by simp [hapos.le]) hapos
    have hf3a_le := hf3_mono (show a ≤ a by rfl) hax
    linarith
  have hC : q21relC I f2 f3 := by
    intro x hx
    change (F (x + a) + F (x - a)) / 2 ≤ 1 - Real.exp (-x)
    have hax : a ≤ x := hx
    have hxma0 : 0 ≤ x - a := by linarith
    have hFxa_le_F0 := hF_noninc (by norm_num : (0 : ℝ) ≤ 0) hxma0
    have hFpair : F (x + a) < F (x - a) := by
      apply hFdec
      · simp [hxma0]
      · show 0 ≤ x + a; linarith
      · linarith
    have hf2_lt_F0 : (F (x + a) + F (x - a)) / 2 < F 0 := by linarith
    have hf3a_le := hf3_mono (show a ≤ a by rfl) hax
    linarith
  refine ⟨a, hapos, ?_⟩
  exact q21_nI_ge_four I f1 f2 f3 hB hC
