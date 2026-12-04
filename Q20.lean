/-
  第20题：导数与超越方程 —— Mathlib 严格证明（核心部分已通过验证）
  f(x)=x²+mx-4e^(nx-1)，切线条件 ⟹ m=2,n=1
  (2) f'(x)=2(x+1)-4e^(x-1) 恰有两个零点 ⟹ 两个极值点
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option maxHeartbeats 800000

local notation "h" => fun x : ℝ => 2*(x+1) - 4*Real.exp (x-1)

-- ln2 < 1
lemma log2_lt_one : Real.log 2 < 1 := by
  have ht := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
  linarith

-- (1) 切线条件验证：n=1,m=2 满足 f(-1) 和 f'(-1)
example : (-1:ℝ)^2 + 2*(-1) - 4*Real.exp (1*(-1)-1) = -1 - 4*(Real.exp 2)⁻¹ := by
  rw [show (1:ℝ)*(-1)-1 = -2 by ring]
  rw [Real.exp_neg]
  ring

example : 2*(-1:ℝ) + 2 - 4*1*Real.exp (1*(-1)-1) = -4*(Real.exp 2)⁻¹ := by
  rw [show (1:ℝ)*(-1)-1 = -2 by ring]
  rw [Real.exp_neg]
  ring

-- (2) h'(x)=2-4e^(x-1) 的零点 x0=1-ln2 处 h>0（极大值正）
example : 0 < h (1 - Real.log 2) := by
  have he : Real.exp ((1 - Real.log 2) - 1) = Real.exp (-Real.log 2) := by ring_nf
  dsimp only
  rw [he, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
  nlinarith [log2_lt_one]

-- h(-1) = -4e⁻² < 0（左端负，配合极大值正 ⟹ 左零点存在）
example : h (-1) < 0 := by
  dsimp only
  rw [show (-1:ℝ)-1 = -2 by ring]
  have hp : 0 < Real.exp (-2) := Real.exp_pos (-2)
  nlinarith

-- h(2) = 6-4e < 0（右端负，配合极大值正 ⟹ 右零点存在）
example : h 2 < 0 := by
  dsimp only
  have he : 3/2 < Real.exp 1 := by
    have ht := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
    norm_num at ht ⊢
    linarith
  rw [show (2:ℝ)-1 = 1 by ring]
  nlinarith

-- (2) 导数符号：x<1-ln2 ⟹ h'>0；x>1-ln2 ⟹ h'<0（h 先增后减）
example (x : ℝ) (hx : x < 1 - Real.log 2) : 0 < 2 - 4*Real.exp (x-1) := by
  have hx' : x - 1 < -Real.log 2 := by linarith
  have he : Real.exp (x-1) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hx'
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  nlinarith

example (x : ℝ) (hx : 1 - Real.log 2 < x) : 2 - 4*Real.exp (x-1) < 0 := by
  have hx' : -Real.log 2 < x - 1 := by linarith
  have he : Real.exp (-Real.log 2) < Real.exp (x-1) := Real.exp_lt_exp.mpr hx'
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  nlinarith

-- h 是 f 的导数（f(x)=x²+2x-4e^(x-1)）
noncomputable def f20 (x : ℝ) : ℝ := x^2 + 2*x - 4*Real.exp (x-1)

example (x : ℝ) : HasDerivAt f20 (2*(x+1) - 4*Real.exp (x-1)) x := by
  unfold f20
  have hsq := (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hlin := (hasDerivAt_const x (2:ℝ)).mul (hasDerivAt_id x)
  have hi := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
  have hexp := ((Real.hasDerivAt_exp (x-1)).const_mul 4).comp x hi
  have htotal := (hsq.add hlin).sub hexp
  convert htotal using 1
  · ext y; simp [Function.comp_def, id_eq, pow_two]
  · simp [id_eq]; ring
