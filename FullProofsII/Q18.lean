import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 18 题（解答题）
  原题：已知椭圆 E: x²/a² + y² = 1 (a>1)，过右焦点且与 x 轴垂直的直线被 E
  截得线段长为 √2。(1) 求 E 的离心率；(2) O 为原点，G(t₀,0) (t₀≠0)；
  A(x₀,y₀) (y₀≠0) 在 E 上，过 A 作 y 轴的垂线，垂足为 B；AO 与 GB 交于 P，
  A 运动时 P 的轨迹为 M。(i) 求 M 的方程；(ii) t₀ 为何值时 M 有对称中心？
  有中心时平移得 M' 使 O 为 M' 的中心，说明 M' 是什么曲线。

  答案：(1) e = √2/2，E: x²/2+y²=1；
  (2)(i) (t₀-x)² = t₀²(x²/2+y²)，即 (1-t₀²/2)x² - t₀²y² - 2t₀x + t₀² = 0
          （y≠0, x≠t₀）；
  (2)(ii) t₀²=2 时无中心；t₀²≠2 时有中心 (2t₀/(2-t₀²), 0)；
          0<t₀²<2 时 M' 为双曲线，t₀²>2 时为椭圆，永不可能是圆。

  对称中心采用的判据（见 q18_IsCenter 的定义）：点 (h,k) 是二次曲线 Q=0 的
  对称中心，当且仅当 ∀ x y, Q x y = 0 ↔ Q (2h-x) (2k-y) = 0，
  即曲线在点反射 (x,y) ↦ (2h-x,2k-y) 下不变；对二次曲线这等价于平移后
  一次项消失。本文件对该判据做了端到端证明，不依赖尚未形式化的“曲线论”。
-/

noncomputable section

-- ==================== 第 (1) 问：通径与离心率 ====================

/-- 右焦点为 (c,0)，c²=a²-1；直线 x=c 与 E 的交点纵坐标满足 y²=1/a²。 -/
theorem q18_latus_rectum {a c y : ℝ} (ha : a ≠ 0) (hc : c ^ 2 = a ^ 2 - 1)
    (hy : c ^ 2 / a ^ 2 + y ^ 2 = 1) : y ^ 2 = 1 / a ^ 2 := by
  field_simp [ha] at hy ⊢
  nlinarith

/-- 直线 x=c 截 E 于 (c, 1/a), (c, -1/a)，故通径长为 2/a。 -/
theorem q18_latus_points {a c : ℝ} (ha : 0 < a) (hc : c ^ 2 = a ^ 2 - 1) :
    c ^ 2 / a ^ 2 + (1 / a) ^ 2 = 1 ∧ c ^ 2 / a ^ 2 + (-1 / a) ^ 2 = 1 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  constructor <;> field_simp [ha0] <;> nlinarith

theorem q18_latus_length {a : ℝ} : (1 / a : ℝ) - (-1 / a) = 2 / a := by
  ring

/-- 由 2/a = √2 端到端推出 e = c/a = √2/2。 -/
theorem q18_part1 {a c : ℝ} (ha : 1 < a) (hc : c ^ 2 = a ^ 2 - 1) (hc0 : 0 ≤ c)
    (hlatus : 2 / a = Real.sqrt 2) : c / a = Real.sqrt 2 / 2 := by
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ha_sq : a ^ 2 = 2 := by
    have hsq := congrArg (fun z : ℝ => z ^ 2) hlatus
    field_simp [ha0] at hsq
    nlinarith [hs2]
  have ha_val : a = Real.sqrt 2 := by
    nlinarith [ha_sq, hs2, Real.sqrt_nonneg 2]
  have hc_sq : c ^ 2 = 1 := by nlinarith
  have hc_val : c = 1 := by nlinarith [hc_sq, hc0]
  rw [ha_val, hc_val]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  nlinarith [hs2]

-- ==================== 第 (2)(i) 问：轨迹的双向对应 ====================

/-- A 在椭圆 E: x₀²/2+y₀²=1 上。 -/
def OnE (x₀ y₀ : ℝ) : Prop := x₀ ^ 2 / 2 + y₀ ^ 2 = 1

/-- P 在直线 AO 上：用行列式形式，x₀=0 时亦成立（此时 AO 为 y 轴）。 -/
def OnAO (x₀ y₀ x y : ℝ) : Prop := x₀ * y - y₀ * x = 0

/-- P 在直线 GB 上（G=(t₀,0), B=(0,y₀)）：行列式形式等价于 x/t₀+y/y₀=1。 -/
def OnGB (t₀ y₀ x y : ℝ) : Prop := y₀ * (x - t₀) + t₀ * y = 0

/-- 轨迹方程的几何形式。 -/
def LocusEq (t₀ x y : ℝ) : Prop := (t₀ - x) ^ 2 = t₀ ^ 2 * (x ^ 2 / 2 + y ^ 2)

/-- 正向：A∈E, y₀≠0，且 P 同时在 AO 与 GB 上 ⇒ P 满足轨迹方程。
    注：若 x₀=-t₀ 则 AO∥GB 无交点 P，条件“P 在两线上”自然不适用。 -/
theorem q18_locus_forward (t₀ x₀ y₀ x y : ℝ) (ht₀ : t₀ ≠ 0) (hy₀ : y₀ ≠ 0)
    (hE : OnE x₀ y₀) (hAO : OnAO x₀ y₀ x y) (hGB : OnGB t₀ y₀ x y) :
    LocusEq t₀ x y := by
  have hx_ne : x ≠ t₀ := by
    intro hx
    subst x
    have hy : y = 0 := by
      have hty : t₀ * y = 0 := by unfold OnGB at hGB; nlinarith
      exact (mul_eq_zero.mp hty).resolve_left ht₀
    subst y
    unfold OnAO at hAO
    have hprod : y₀ * t₀ = 0 := by nlinarith
    exact (mul_ne_zero hy₀ ht₀) hprod
  have hy_ne : y ≠ 0 := by
    intro hy
    subst y
    have hx0 : x = 0 := by
      unfold OnAO at hAO
      have hprod : y₀ * x = 0 := by nlinarith
      exact (mul_eq_zero.mp hprod).resolve_left hy₀
    subst x
    unfold OnGB at hGB
    have hprod : y₀ * t₀ = 0 := by nlinarith
    exact (mul_ne_zero hy₀ ht₀) hprod
  have htx_ne : t₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx_ne)
  have hy₀_num : y₀ * (t₀ - x) = t₀ * y := by
    unfold OnGB at hGB
    nlinarith
  have hcross : x₀ * y = y₀ * x := by
    unfold OnAO at hAO
    nlinarith
  have hx₀_num : x₀ * (t₀ - x) = t₀ * x := by
    have hmul1 : x₀ * (t₀ - x) * y = (t₀ * x) * y := by
      calc
        x₀ * (t₀ - x) * y = (x₀ * y) * (t₀ - x) := by ring
        _ = (y₀ * x) * (t₀ - x) := by rw [hcross]
        _ = (y₀ * (t₀ - x)) * x := by ring
        _ = (t₀ * y) * x := by rw [hy₀_num]
        _ = (t₀ * x) * y := by ring
    have hmul : (x₀ * (t₀ - x) - t₀ * x) * y = 0 := by nlinarith [hmul1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy_ne)
  have hx₀_val : x₀ = t₀ * x / (t₀ - x) := by
    apply (eq_div_iff htx_ne).2
    exact hx₀_num
  have hy₀_val : y₀ = t₀ * y / (t₀ - x) := by
    apply (eq_div_iff htx_ne).2
    exact hy₀_num
  unfold OnE at hE
  rw [hx₀_val, hy₀_val] at hE
  field_simp [htx_ne] at hE
  unfold LocusEq
  field_simp [htx_ne]
  nlinarith [hE]

/-- 反向：满足方程且 y≠0, x≠t₀ 的 P 由 A=(t₀x/(t₀-x), t₀y/(t₀-x)) 产生。 -/
theorem q18_locus_converse (t₀ x y : ℝ) (ht₀ : t₀ ≠ 0) (hy : y ≠ 0) (hx : x ≠ t₀)
    (hM : LocusEq t₀ x y) :
    ∃ x₀ y₀ : ℝ, y₀ ≠ 0 ∧ OnE x₀ y₀ ∧ OnAO x₀ y₀ x y ∧ OnGB t₀ y₀ x y := by
  have htx_ne : t₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  refine ⟨t₀ * x / (t₀ - x), t₀ * y / (t₀ - x), ?_, ?_, ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero ht₀ hy) htx_ne
  · unfold OnE
    unfold LocusEq at hM
    field_simp [htx_ne] at hM ⊢
    nlinarith [hM]
  · unfold OnAO
    field_simp [htx_ne]
    ring
  · unfold OnGB
    field_simp [htx_ne]
    ring

-- ==================== 第 (2)(ii) 问：中心与曲线类型 ====================

/-- 展开后的二次曲线方程。 -/
def Q (t₀ x y : ℝ) : ℝ := (1 - t₀ ^ 2 / 2) * x ^ 2 - t₀ ^ 2 * y ^ 2 - 2 * t₀ * x + t₀ ^ 2

theorem q18_locus_eq_iff_Q (t₀ x y : ℝ) : LocusEq t₀ x y ↔ Q t₀ x y = 0 := by
  unfold LocusEq Q
  constructor <;> intro h <;> nlinarith

/-- 判据：(h,k) 是对称中心 ⇔ 曲线在关于 (h,k) 的点反射下不变。 -/
def IsCenter (t₀ h k : ℝ) : Prop :=
  ∀ x y : ℝ, Q t₀ x y = 0 ↔ Q t₀ (2 * h - x) (2 * k - y) = 0

/-- 对称中心横坐标。 -/
def centerH (t₀ : ℝ) : ℝ := 2 * t₀ / (2 - t₀ ^ 2)

/-- 平移 M' 的方程右端：Q(X+h, Y)=0 ⇔ acoef·X²+ccoef·Y²=rhs。 -/
def rhs (t₀ : ℝ) : ℝ := t₀ ^ 4 / (2 - t₀ ^ 2)
def acoef (t₀ : ℝ) : ℝ := 1 - t₀ ^ 2 / 2
def ccoef (t₀ : ℝ) : ℝ := -t₀ ^ 2

/-- t₀²=2 时二次项 x² 消失，曲线为抛物线型，无对称中心。 -/
theorem q18_no_center_sq_eq_two (t₀ h k : ℝ) (htsq : t₀ ^ 2 = 2) : ¬ IsCenter t₀ h k := by
  intro hcenter
  have hA : 1 - t₀ ^ 2 / 2 = 0 := by nlinarith
  have hQX (y : ℝ) : Q t₀ (t₀ * (1 - y ^ 2) / 2) y = 0 := by
    unfold Q
    rw [hA]
    ring
  have hgen (y : ℝ) : y ^ 2 - 2 * k * y + t₀ * h - 1 + 2 * k ^ 2 = 0 := by
    have hp := (hcenter (t₀ * (1 - y ^ 2) / 2) y).mp (hQX y)
    unfold Q at hp
    rw [hA] at hp
    nlinarith [hp, htsq]
  have h0 := hgen 0
  have h1 := hgen 1
  have h2 := hgen 2
  nlinarith

/-- t₀²≠2 时 (2t₀/(2-t₀²), 0) 确为对称中心。 -/
theorem q18_center_exists (t₀ : ℝ) (htsq : t₀ ^ 2 ≠ 2) : IsCenter t₀ (centerH t₀) 0 := by
  have hden : 2 - t₀ ^ 2 ≠ 0 := by
    intro h
    apply htsq
    nlinarith
  intro x y
  have hsym : Q t₀ (2 * centerH t₀ - x) (2 * 0 - y) = Q t₀ x y := by
    unfold Q centerH
    field_simp [hden]
    ring
  rw [hsym]

/-- 平移后的等价形式：Q(X+h,Y)=0 ⇔ acoef·X²+ccoef·Y²=rhs。 -/
theorem q18_translation_formula (t₀ X Y : ℝ) (htsq : t₀ ^ 2 ≠ 2) :
    Q t₀ (X + centerH t₀) Y = 0 ↔ acoef t₀ * X ^ 2 + ccoef t₀ * Y ^ 2 = rhs t₀ := by
  have hden : 2 - t₀ ^ 2 ≠ 0 := by
    intro h
    apply htsq
    nlinarith
  unfold Q centerH acoef ccoef rhs
  field_simp [hden]
  constructor <;> intro h <;> nlinarith [h]

/-- 平移后 O 是 M' 的对称中心（方程只含 X², Y²）。 -/
theorem q18_translated_center_origin (t₀ : ℝ) (htsq : t₀ ^ 2 ≠ 2) :
    ∀ X Y : ℝ, Q t₀ (X + centerH t₀) Y = 0 ↔ Q t₀ (-X + centerH t₀) (-Y) = 0 := by
  intro X Y
  rw [q18_translation_formula t₀ X Y htsq,
      q18_translation_formula t₀ (-X) (-Y) htsq]
  ring_nf

/-- 0<t₀²<2 时 M' 是双曲线：存在正 p,q 使 X²/p - Y²/q = 1。 -/
theorem q18_hyperbola_form (t₀ : ℝ) (ht₀ : t₀ ≠ 0) (hlt : t₀ ^ 2 < 2) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
      (∀ X Y : ℝ, Q t₀ (X + centerH t₀) Y = 0 ↔ X ^ 2 / p - Y ^ 2 / q = 1) := by
  refine ⟨rhs t₀ / acoef t₀, rhs t₀ / (-ccoef t₀), ?_, ?_, ?_⟩
  · have hdenpos : 0 < 2 - t₀ ^ 2 := by nlinarith
    have ht4pos : 0 < t₀ ^ 4 := by nlinarith [sq_pos_of_ne_zero ht₀]
    have hacpos : 0 < acoef t₀ := by unfold acoef; nlinarith
    have hrhs_pos : 0 < rhs t₀ := by unfold rhs; exact div_pos ht4pos hdenpos
    exact div_pos hrhs_pos hacpos
  · have hdenpos : 0 < 2 - t₀ ^ 2 := by nlinarith
    have ht4pos : 0 < t₀ ^ 4 := by nlinarith [sq_pos_of_ne_zero ht₀]
    have hccpos : 0 < -ccoef t₀ := by unfold ccoef; nlinarith [sq_pos_of_ne_zero ht₀]
    have hrhs_pos : 0 < rhs t₀ := by unfold rhs; exact div_pos ht4pos hdenpos
    exact div_pos hrhs_pos hccpos
  · intro X Y
    have hden : 2 - t₀ ^ 2 ≠ 0 := by
      intro h
      nlinarith
    have ht2ne : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht₀
    unfold Q centerH rhs acoef ccoef
    field_simp [hden, ht2ne]
    constructor <;> intro h <;> nlinarith [h]

/-- t₀²>2 时 M' 是椭圆：存在正 p,q 使 X²/p + Y²/q = 1。 -/
theorem q18_ellipse_form (t₀ : ℝ) (hgt : 2 < t₀ ^ 2) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
      (∀ X Y : ℝ, Q t₀ (X + centerH t₀) Y = 0 ↔ X ^ 2 / p + Y ^ 2 / q = 1) := by
  refine ⟨(-rhs t₀) / (-acoef t₀), (-rhs t₀) / (-ccoef t₀), ?_, ?_, ?_⟩
  · have hdenneg : 2 - t₀ ^ 2 < 0 := by nlinarith
    have ht4pos : 0 < t₀ ^ 4 := by nlinarith
    have hrhs_neg : rhs t₀ < 0 := by unfold rhs; exact div_neg_of_pos_of_neg ht4pos hdenneg
    have hnrhs : 0 < -rhs t₀ := neg_pos.mpr hrhs_neg
    have hnacoef : 0 < -acoef t₀ := by unfold acoef; nlinarith
    exact div_pos hnrhs hnacoef
  · have hdenneg : 2 - t₀ ^ 2 < 0 := by nlinarith
    have ht4pos : 0 < t₀ ^ 4 := by nlinarith
    have hrhs_neg : rhs t₀ < 0 := by unfold rhs; exact div_neg_of_pos_of_neg ht4pos hdenneg
    have hnrhs : 0 < -rhs t₀ := neg_pos.mpr hrhs_neg
    have hnccoef : 0 < -ccoef t₀ := by unfold ccoef; nlinarith
    exact div_pos hnrhs hnccoef
  · intro X Y
    have hden : 2 - t₀ ^ 2 ≠ 0 := by
      intro h
      nlinarith
    have htne : t₀ ≠ 0 := by nlinarith
    unfold Q centerH rhs acoef ccoef
    field_simp [hden, htne]
    ring_nf
    constructor <;> intro h <;> nlinarith [h]

/-- 圆的标准形要求两分母相等，即 acoef=ccoef；但 acoef-ccoef=(2+t₀²)/2>0，永不为 0。 -/
theorem q18_not_circle (t₀ : ℝ) : acoef t₀ ≠ ccoef t₀ := by
  unfold acoef ccoef
  nlinarith [sq_nonneg t₀]

/-- 椭圆情形下两分母确实不等，故绝不是圆。 -/
theorem q18_ellipse_denoms_ne (t₀ : ℝ) (hgt : 2 < t₀ ^ 2) :
    (-rhs t₀) / (-acoef t₀) ≠ (-rhs t₀) / (-ccoef t₀) := by
  have hden : 2 - t₀ ^ 2 ≠ 0 := by
    intro h
    nlinarith
  have ht4pos : 0 < t₀ ^ 4 := by nlinarith
  have hrhs_ne : rhs t₀ ≠ 0 := by
    unfold rhs
    exact ne_of_lt (div_neg_of_pos_of_neg ht4pos (by nlinarith : 2 - t₀ ^ 2 < 0))
  have hac_ne : -acoef t₀ ≠ 0 := by unfold acoef; nlinarith
  have hcc_ne : -ccoef t₀ ≠ 0 := by unfold ccoef; nlinarith
  intro heq
  have hacoef_ne : acoef t₀ ≠ 0 := by unfold acoef; nlinarith
  have hccoef_ne : ccoef t₀ ≠ 0 := by unfold ccoef; nlinarith
  have hcoef : acoef t₀ = ccoef t₀ := by
    field_simp [hrhs_ne, hac_ne, hcc_ne, hacoef_ne, hccoef_ne] at heq
    exact heq.symm
  exact q18_not_circle t₀ hcoef
