import Mathlib.Tactic

/-
  2026 天津卷 第6题（原卷答案 A）
  f(x)=|ln x|，a=f(2^0.3)，b=f(3^0.3)，c=f(3^-0.5)。
  因 2^0.3>1, 3^0.3>1, 3^-0.5<1，有
    a = 0.3 ln2, b = 0.3 ln3, c = 0.5 ln3，
  由 ln2<ln3 且 ln3>0 得 a < b < c，即选项 A。
-/
example : |Real.log ((2 : ℝ) ^ (0.3 : ℝ))| < |Real.log ((3 : ℝ) ^ (0.3 : ℝ))| ∧
    |Real.log ((3 : ℝ) ^ (0.3 : ℝ))| < |Real.log ((3 : ℝ) ^ (-0.5 : ℝ))| := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h1 : Real.log ((2 : ℝ) ^ (0.3 : ℝ)) = (0.3 : ℝ) * Real.log 2 :=
    Real.log_rpow (by norm_num : (0 : ℝ) < 2) (0.3 : ℝ)
  have h2 : Real.log ((3 : ℝ) ^ (0.3 : ℝ)) = (0.3 : ℝ) * Real.log 3 :=
    Real.log_rpow (by norm_num : (0 : ℝ) < 3) (0.3 : ℝ)
  have h3 : Real.log ((3 : ℝ) ^ (-0.5 : ℝ)) = (-0.5 : ℝ) * Real.log 3 :=
    Real.log_rpow (by norm_num : (0 : ℝ) < 3) (-0.5 : ℝ)
  constructor
  · rw [h1, h2, abs_of_pos (mul_pos (by norm_num) hlog2pos),
        abs_of_pos (mul_pos (by norm_num) hlog3pos)]
    nlinarith
  · rw [h2, h3, abs_of_pos (mul_pos (by norm_num) hlog3pos),
        abs_of_neg (mul_neg_of_neg_of_pos (by norm_num) hlog3pos)]
    nlinarith
