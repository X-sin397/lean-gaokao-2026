import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

noncomputable section
open Real

/-
  2026 上海卷 第20题（原卷完整结论）
  Γ: x²−y²=1，F₁,F₂ 为左、右焦点。
  (1) 点 (2,0) 到 Γ 渐近线的距离 = √2。
  (2) P 在 Γ 上，PF₁·PF₂=1，△PF₁F₂ 面积 = √2。
  (3) Ω 按原卷象限限制；过 F₂ 的直线 l 交 Ω 于 P,Q（一、四象限），
      m 交 Ω 于 M,N（三、四象限）。存在正数 λ 使任意 l 有唯一 m 满足
      |MN|=λ|PQ| ⟺ λ≥9/7。
  端到端覆盖：焦点弦长公式、|PQ|∈(2,+∞)、|MN|∈(18/7,+∞)、λ 判定全链。
-/

/-- (1) 点 (2,0) 到渐近线 x−y=0 的距离 d=√2。 -/
example : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- (2) 由 x²−y²=1 与 x²+y²=3 解出 y²=1。 -/
example (x y : ℝ) (h1 : x ^ 2 - y ^ 2 = 1) (h2 : x ^ 2 + y ^ 2 = 3) : y ^ 2 = 1 := by
  nlinarith

/-- (2) 三角形面积 = ½·2√2·|y| = √2（因 |y|=1）。 -/
example (y : ℝ) (hy : y ^ 2 = 1) :
    (1 / 2 : ℝ) * (2 * Real.sqrt 2) * |y| = Real.sqrt 2 := by
  have hyabs : |y| = 1 := by
    have hsqabs : |y| ^ 2 = 1 := by
      rw [sq_abs]
      exact hy
    nlinarith [abs_nonneg y, sq_nonneg (|y| - 1)]
  rw [hyabs]
  ring

/-- 直线 x=ty+√2 与双曲线 x²−y²=1 的交点纵坐标满足 (t²−1)y²+2√2ty+1=0。 -/
lemma q20_quad (t y : ℝ) (h : (t * y + Real.sqrt 2) ^ 2 - y ^ 2 = 1) :
    (t ^ 2 - 1) * y ^ 2 + 2 * Real.sqrt 2 * t * y + 1 = 0 := by
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by norm_num
  nlinarith

/-- 韦达：两根差的平方 = 4(t²+1)/(t²−1)²。 -/
lemma q20_rootdiff_sq (t y1 y2 : ℝ) (htd : t ^ 2 - 1 ≠ 0)
    (h1 : (t ^ 2 - 1) * y1 ^ 2 + 2 * Real.sqrt 2 * t * y1 + 1 = 0)
    (h2 : (t ^ 2 - 1) * y2 ^ 2 + 2 * Real.sqrt 2 * t * y2 + 1 = 0)
    (hne : y1 ≠ y2) :
    (y1 - y2) ^ 2 = 4 * (t ^ 2 + 1) / (t ^ 2 - 1) ^ 2 := by
  have hdiff : (y1 - y2) * ((t ^ 2 - 1) * (y1 + y2) + 2 * Real.sqrt 2 * t) = 0 := by
    nlinarith
  have hsum : (t ^ 2 - 1) * (y1 + y2) + 2 * Real.sqrt 2 * t = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hprod : (t ^ 2 - 1) * y1 * y2 = 1 := by
    have hb : 2 * Real.sqrt 2 * t = -(t ^ 2 - 1) * (y1 + y2) := by linarith
    rw [hb] at h1
    nlinarith
  have hsum' : y1 + y2 = -(2 * Real.sqrt 2 * t) / (t ^ 2 - 1) := by
    field_simp [htd] at hsum ⊢
    linarith
  have hprod' : y1 * y2 = 1 / (t ^ 2 - 1) := by
    field_simp [htd] at hprod ⊢
    linarith
  have hsq : (y1 - y2) ^ 2 = (y1 + y2) ^ 2 - 4 * (y1 * y2) := by ring
  rw [hsq, hsum', hprod']
  field_simp [htd]
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by norm_num
  nlinarith

/-- 焦点弦长公式：|PQ| = 2(t²+1)/|t²−1|。 -/
lemma q20_chord_formula (t y1 y2 : ℝ) (htd : t ^ 2 - 1 ≠ 0)
    (h1 : (t ^ 2 - 1) * y1 ^ 2 + 2 * Real.sqrt 2 * t * y1 + 1 = 0)
    (h2 : (t ^ 2 - 1) * y2 ^ 2 + 2 * Real.sqrt 2 * t * y2 + 1 = 0)
    (hne : y1 ≠ y2) :
    Real.sqrt (((t * y1 + Real.sqrt 2) - (t * y2 + Real.sqrt 2)) ^ 2 + (y1 - y2) ^ 2)
      = 2 * (t ^ 2 + 1) / |t ^ 2 - 1| := by
  have hrd := q20_rootdiff_sq t y1 y2 htd h1 h2 hne
  have hdx : (t * y1 + Real.sqrt 2) - (t * y2 + Real.sqrt 2) = t * (y1 - y2) := by ring
  rw [hdx]
  have hsqeq : (t * (y1 - y2)) ^ 2 + (y1 - y2) ^ 2 =
      (2 * (t ^ 2 + 1) / (t ^ 2 - 1)) ^ 2 := by
    rw [mul_pow, hrd]
    field_simp [htd]
    ring
  rw [hsqeq, Real.sqrt_sq_eq_abs]
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by nlinarith [sq_nonneg t] : 0 < t ^ 2 + 1)]

/-- 焦点弦长函数。 -/
def q20chord (t : ℝ) : ℝ := 2 * (t ^ 2 + 1) / |t ^ 2 - 1|

/-- 直线 l（t∈(0,1)）：弦长 > 2。 -/
lemma q20PQ_gt_two (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : 2 < q20chord t := by
  unfold q20chord
  have ht2lt : t ^ 2 < 1 := by nlinarith [sq_nonneg t, sq_nonneg (t - 1)]
  rw [abs_of_neg (by linarith : t ^ 2 - 1 < 0)]
  rw [show -(t ^ 2 - 1) = 1 - t ^ 2 by ring]
  rw [lt_div_iff₀ (by linarith : 0 < 1 - t ^ 2)]
  nlinarith [sq_pos_of_ne_zero (ne_of_gt ht0)]

/-- 直线 l（t∈(0,1)）：弦长取遍 (2,+∞)。 -/
lemma q20PQ_surj (s : ℝ) (hs : 2 < s) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q20chord t = s := by
  let q : ℝ := (s - 2) / (s + 2)
  have hsp : 0 < s + 2 := by linarith
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one hsp]; linarith
  let t : ℝ := Real.sqrt q
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    nlinarith
  refine ⟨t, ht0, ht1, ?_⟩
  have ht2 : t ^ 2 = q := by dsimp [t]; rw [Real.sq_sqrt hq0.le]
  unfold q20chord
  rw [ht2]
  rw [abs_of_neg (by linarith : q - 1 < 0)]
  dsimp [q]
  field_simp [ne_of_gt hsp]
  ring

/-- 直线 m（n∈(1,2√2)）：弦长 > 18/7。 -/
lemma q20MN_gt (n : ℝ) (hn1 : 1 < n) (hn2 : n < 2 * Real.sqrt 2) :
    18 / 7 < q20chord n := by
  unfold q20chord
  have hn2sq : n ^ 2 < 8 := by
    have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by norm_num
    nlinarith [Real.sqrt_nonneg 2, sq_nonneg (n - 2 * Real.sqrt 2)]
  rw [abs_of_pos (by nlinarith : 0 < n ^ 2 - 1)]
  rw [lt_div_iff₀ (by nlinarith : 0 < n ^ 2 - 1)]
  nlinarith

/-- √8 = 2√2。 -/
lemma q20_sqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h1 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  have h2 : 0 ≤ 2 * Real.sqrt 2 := by positivity
  have hs8 : (Real.sqrt 8) ^ 2 = (8 : ℝ) := by norm_num
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by norm_num
  nlinarith

/-- 直线 m（n∈(1,2√2)）：弦长取遍 (18/7,+∞)，且 n 唯一。 -/
lemma q20MN_surj_unique (r : ℝ) (hr : 18 / 7 < r) :
    ∃! n : ℝ, 1 < n ∧ n < 2 * Real.sqrt 2 ∧ q20chord n = r := by
  let q : ℝ := (r + 2) / (r - 2)
  have hr2 : 2 < r := by linarith
  have hrm : 0 < r - 2 := by linarith
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : 1 < q := by dsimp [q]; rw [lt_div_iff₀ hrm]; linarith
  have hq8 : q < 8 := by dsimp [q]; rw [div_lt_iff₀ hrm]; nlinarith
  let n : ℝ := Real.sqrt q
  have hn1 : 1 < n := by
    dsimp [n]
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith
  have hn2 : n < 2 * Real.sqrt 2 := by
    dsimp [n]
    rw [← q20_sqrt8]
    exact Real.sqrt_lt_sqrt hq0.le hq8
  have hn2v : n ^ 2 = q := by dsimp [n]; rw [Real.sq_sqrt hq0.le]
  have hnchord : q20chord n = r := by
    unfold q20chord
    rw [hn2v]
    rw [abs_of_pos (by linarith : 0 < q - 1)]
    dsimp [q]
    field_simp [ne_of_gt hrm]
    ring
  refine ⟨n, ⟨hn1, hn2, hnchord⟩, ?_⟩
  intro y hy
  rcases hy with ⟨hy1, hy2, hychord⟩
  have hy2sq : 1 < y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
  have hya : |y ^ 2 - 1| = y ^ 2 - 1 := abs_of_pos (by linarith)
  unfold q20chord at hychord
  rw [hya] at hychord
  have hyq : y ^ 2 = q := by
    have hne : 0 < y ^ 2 - 1 := by linarith
    have hychord' : 2 * (y ^ 2 + 1) = (y ^ 2 - 1) * r := by
      field_simp [ne_of_gt hne] at hychord
      exact hychord
    dsimp [q]
    field_simp [ne_of_gt hrm]
    nlinarith
  have hypos : 0 < y := by linarith
  have hnpos : 0 < n := by linarith
  nlinarith [sq_nonneg (y - n)]

/-- λ 判定全链：对任意 l（弦长 s>2）存在唯一 m（弦长 λs）⟺ λ≥9/7。 -/
lemma q20_lambda (lam : ℝ) (hlam : 0 < lam) :
    (∀ s : ℝ, 2 < s → ∃! n : ℝ, 1 < n ∧ n < 2 * Real.sqrt 2 ∧ q20chord n = lam * s)
      ↔ lam ≥ 9 / 7 := by
  constructor
  · intro h
    by_contra hnot
    have hlt : lam < 9 / 7 := by linarith
    let s0 : ℝ := 2 + (18 / 7 - 2 * lam) / (2 * lam)
    have hnum : 0 < 18 / 7 - 2 * lam := by nlinarith
    have hden : 0 < 2 * lam := by positivity
    have hfrac : 0 < (18 / 7 - 2 * lam) / (2 * lam) := div_pos hnum hden
    have hs0 : 2 < s0 := by dsimp [s0]; linarith
    have hprodl : lam * s0 < 18 / 7 := by
      dsimp [s0]
      field_simp [ne_of_gt hlam]
      nlinarith
    rcases (h s0 hs0) with ⟨n, hn, _⟩
    rcases hn with ⟨hn1, hn2, hnchord⟩
    rw [← hnchord] at hprodl
    have hgt := q20MN_gt n hn1 hn2
    linarith
  · intro hge s hs
    have hprod : 18 / 7 < lam * s := by nlinarith
    exact q20MN_surj_unique (lam * s) hprod
