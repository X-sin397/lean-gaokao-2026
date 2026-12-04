import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-
  2026 北京卷 第5题（原卷完整结论）
  f(x) = ln((5+x)/(5-x)) 是奇函数且在定义域 (-5,5) 上单调递增，答案 D。
-/
noncomputable def f5full (x : ℝ) : ℝ := Real.log ((5 + x) / (5 - x))

example : (∀ x : ℝ, -5 < x → x < 5 → f5full (-x) = - f5full x) ∧
    StrictMonoOn f5full (Set.Ioo (-5 : ℝ) 5) := by
  constructor
  · intro x hx1 hx2
    unfold f5full
    have h1 : 5 + (-x) = 5 - x := by ring
    have h2 : 5 - (-x) = 5 + x := by ring
    rw [h1, h2]
    have hp1 : 5 - x ≠ 0 := by linarith
    have hp2 : 5 + x ≠ 0 := by linarith
    rw [Real.log_div hp1 hp2, Real.log_div hp2 hp1]
    ring
  · have hmono : StrictMonoOn (fun x : ℝ => Real.log (5 + x) - Real.log (5 - x)) (Set.Ioo (-5 : ℝ) 5) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · apply ContinuousOn.sub
        · apply ContinuousOn.log
          · fun_prop
          · intro x hx; linarith [hx.1, hx.2]
        · apply ContinuousOn.log
          · fun_prop
          · intro x hx; linarith [hx.1, hx.2]
      · intro x hxint
        have hx : x ∈ Set.Ioo (-5 : ℝ) 5 := by simpa only [interior_Ioo] using hxint
        have hx1 : 5 + x ≠ 0 := by linarith [hx.1, hx.2]
        have hx2 : 5 - x ≠ 0 := by linarith [hx.1, hx.2]
        have hd1 : HasDerivAt (fun y : ℝ => Real.log (5 + y)) (5 + x)⁻¹ x := by
          simpa [Function.comp_def] using (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_const x 5).add (hasDerivAt_id x))
        have hd2 : HasDerivAt (fun y : ℝ => Real.log (5 - y)) (-(5 - x)⁻¹) x := by
          simpa [Function.comp_def] using (Real.hasDerivAt_log hx2).comp x ((hasDerivAt_const x 5).sub (hasDerivAt_id x))
        have hd : HasDerivAt (fun y : ℝ => Real.log (5 + y) - Real.log (5 - y)) ((5 + x)⁻¹ + (5 - x)⁻¹) x := by
          convert hd1.sub hd2 using 1
          ring
        rw [hd.deriv]
        have hp1 : 0 < 5 + x := by linarith [hx.1]
        have hp2 : 0 < 5 - x := by linarith [hx.2]
        positivity
    intro x hx y hy hxy
    have hxp : 0 < 5 + x := by linarith [hx.1]
    have hxm : 0 < 5 - x := by linarith [hx.2]
    have hyp : 0 < 5 + y := by linarith [hy.1]
    have hym : 0 < 5 - y := by linarith [hy.2]
    have hxlog : f5full x = Real.log (5 + x) - Real.log (5 - x) := by
      unfold f5full
      rw [Real.log_div (ne_of_gt hxp) (ne_of_gt hxm)]
    have hylog : f5full y = Real.log (5 + y) - Real.log (5 - y) := by
      unfold f5full
      rw [Real.log_div (ne_of_gt hyp) (ne_of_gt hym)]
    rw [hxlog, hylog]
    exact hmono hx hy hxy
