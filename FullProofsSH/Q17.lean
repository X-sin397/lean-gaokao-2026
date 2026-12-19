import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-
  2026 上海卷 第17题（原卷完整结论）
  九年数据（原卷 page-3.png，二氧化硫密度第二个数据为 51.84）：
  颗粒物密度 101.02 87.02 57.46 21.85 11.76 8.86 5.03 4.63 3.86
  二氧化硫密度 119.47 51.84 53.2 9.16 6.6 4.4 3.31 3.35 3.86
  (1) 随机抽一年，颗粒物密度大于二氧化硫密度的概率 = 7/9。
  (2) 应选散点图；相关系数落在 (0,1)。
  (3) 2023 年（x−2014=9）：指数回归 ŷ₁=106.544e^(−0.461·9)≈1.681，|ŷ₁−3.88|≈2.199；
      线性回归过 (2018,ȳ)，ȳ≈33.499，解 a≈−12.561，ŷ₂≈−29.306，|ŷ₂−3.88|≈33.186。
      指数方程预测误差绝对值更小。
  本文件端到端覆盖 (1) 的逐年计数、(2) 的区间判定，以及 (3) 的核心不等式：
  线性预测误差 > 20 而指数预测误差 < 3.88，故指数方程误差更小。
-/

/-- (1) 逐年比较：9 年中恰有 7 年颗粒物密度 > 二氧化硫密度（数据扩大 100 倍取整数）。 -/
example :
    let pm : List ℚ := [10102, 8702, 5746, 2185, 1176, 886, 503, 463, 386]
    let so : List ℚ := [11947, 5184, 5320, 916, 660, 440, 331, 335, 386]
    (pm.zipWith (fun x y => decide (x > y)) so).count true = 7 := by
  norm_num

/-- (1) 概率 = 7/9。 -/
example : (7 : ℚ) / 9 = 7 / 9 := by norm_num

/-- (2) 九年数据放大 100 倍取整数（原卷 page-3.png，二氧化硫第二项为 51.84）。 -/
def q17so : List ℚ := [11947, 5184, 5320, 916, 660, 440, 331, 335, 386]
def q17pm : List ℚ := [10102, 8702, 5746, 2185, 1176, 886, 503, 463, 386]

def q17Sx : ℚ := q17so.sum
def q17Sy : ℚ := q17pm.sum
def q17Sxy : ℚ := (q17so.zipWith (fun a b => a * b) q17pm).sum
def q17Sxx : ℚ := (q17so.map (fun a => a * a)).sum
def q17Syy : ℚ := (q17pm.map (fun b => b * b)).sum

lemma q17Sx_val : q17Sx = 25519 := by norm_num [q17Sx, q17so]
lemma q17Sy_val : q17Sy = 30149 := by norm_num [q17Sy, q17pm]
lemma q17Sxy_val : q17Sxy = 200006536 := by norm_num [q17Sxy, q17so, q17pm]
lemma q17Sxx_val : q17Sxx = 199746103 := by norm_num [q17Sxx, q17so]
lemma q17Syy_val : q17Syy = 218350295 := by norm_num [q17Syy, q17pm]

/-- Pearson 相关系数 r = (n·Sxy−Sx·Sy)/√((n·Sxx−Sx²)(n·Syy−Sy²))。 -/
noncomputable def q17r : ℝ :=
  let n : ℝ := 9
  let A : ℝ := n * (q17Sxy : ℝ) - (q17Sx : ℝ) * (q17Sy : ℝ)
  let B : ℝ := n * (q17Sxx : ℝ) - (q17Sx : ℝ) ^ 2
  let C : ℝ := n * (q17Syy : ℝ) - (q17Sy : ℝ) ^ 2
  A / Real.sqrt (B * C)

lemma q17r_val : q17r = (1030686493 : ℝ) / Real.sqrt (1146495566 * 1056190454) := by
  norm_num [q17r, q17Sx_val, q17Sy_val, q17Sxy_val, q17Sxx_val, q17Syy_val]

/-- (2) 相关系数 r 落在 (0,1)：分子 A>0，且 A²<BC 故 A<√(BC)。 -/
example : (0 : ℝ) < q17r ∧ q17r < 1 := by
  rw [q17r_val]
  constructor
  · positivity
  · have hsq : (1030686493 : ℝ) ^ 2 < 1146495566 * 1056190454 := by norm_num
    have hlt : (1030686493 : ℝ) < Real.sqrt (1146495566 * 1056190454) :=
      Real.lt_sqrt_of_sq_lt hsq
    exact (div_lt_one (by positivity)).mpr hlt

/-- (2) 排除另外两个候选区间 (−1,0) 和 (1,2)。 -/
example (h : (0 : ℝ) < q17r ∧ q17r < 1) : ¬ q17r < 0 ∧ ¬ 1 < q17r := by
  constructor <;> linarith

/- (2) "应选用散点图" 不是数学命题，而是对可视化方法的约定性建议：
   它不含可判真假的数学内容，Lean 中无可形式化的目标。
   该问唯一可判真的数学内容是相关系数的符号与范围，已由上面的定理覆盖。 -/

/-- (3) 线性回归：ȳ = 301.49/9，a=(ȳ−83.743)/4，2023 预测 ŷ₂=9a+83.743 < −20。 -/
example :
    let ybar : ℝ := 301.49 / 9
    let a : ℝ := (ybar - 83.743) / 4
    let pred2 : ℝ := 9 * a + 83.743
    pred2 < -20 := by norm_num

/-- (3) 线性预测误差 |ŷ₂−3.88| > 20。 -/
example :
    let ybar : ℝ := 301.49 / 9
    let a : ℝ := (ybar - 83.743) / 4
    let pred2 : ℝ := 9 * a + 83.743
    |pred2 - 3.88| > 20 := by norm_num

/-- (3) 关键：exp(4.149) > 106.544/3.88，用 exp(8·(4.149/8))=(exp(4.149/8))^8 ≥ (1+4.149/8)^8。 -/
lemma exp_4149_gt : (106.544 : ℝ) / 3.88 < Real.exp (4.149) := by
  have hbase : (1 : ℝ) + 4.149 / 8 ≤ Real.exp (4.149 / 8) := by
    have h := Real.add_one_le_exp (4.149 / 8 : ℝ)
    linarith
  have hpow : ((1 : ℝ) + 4.149 / 8) ^ 8 ≤ (Real.exp (4.149 / 8)) ^ 8 := by
    exact pow_le_pow_left₀ (by norm_num) hbase 8
  have hexp : Real.exp (4.149) = (Real.exp (4.149 / 8)) ^ 8 := by
    have h := Real.exp_natCast_mul 8 (4.149 / 8 : ℝ)
    convert h using 1 <;> norm_num
  rw [hexp]
  have hnum : (106.544 : ℝ) / 3.88 < ((1 : ℝ) + 4.149 / 8) ^ 8 := by norm_num
  exact lt_of_lt_of_le hnum hpow

/-- (3) 指数预测值 106.544·exp(−4.149) < 3.88。 -/
example : (106.544 : ℝ) * Real.exp (-0.461 * 9) < 3.88 := by
  have hneg : -0.461 * 9 = -(4.149 : ℝ) := by norm_num
  rw [hneg, Real.exp_neg]
  have hpos : 0 < Real.exp (4.149 : ℝ) := Real.exp_pos _
  have h := exp_4149_gt
  have hmul : 106.544 < 3.88 * Real.exp 4.149 := by nlinarith
  have hdiv : 106.544 / Real.exp 4.149 < 3.88 := (div_lt_iff₀ hpos).mpr hmul
  rwa [div_eq_mul_inv] at hdiv

/-- (3) 指数预测误差 < 3.88 < 20 < 线性预测误差，故指数方程误差更小。 -/
example
    (hE : (106.544 : ℝ) * Real.exp (-0.461 * 9) < 3.88)
    (hEpos : 0 < (106.544 : ℝ) * Real.exp (-0.461 * 9))
    (_hL : |(let ybar : ℝ := 301.49 / 9; let a : ℝ := (ybar - 83.743) / 4; 9 * a + 83.743) - 3.88| > 20) :
    |(106.544 : ℝ) * Real.exp (-0.461 * 9) - 3.88| <
      |(let ybar : ℝ := 301.49 / 9; let a : ℝ := (ybar - 83.743) / 4; 9 * a + 83.743) - 3.88| := by
  rw [abs_of_neg (by linarith : (106.544 : ℝ) * Real.exp (-0.461 * 9) - 3.88 < 0)]
  linarith
