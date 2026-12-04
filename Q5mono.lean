import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable def f5 (x : ℝ) : ℝ := Real.log (5+x) - Real.log (5-x)

example : StrictMonoOn f5 (Set.Ioo (-5 : ℝ) 5) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · apply ContinuousOn.sub
    · apply ContinuousOn.log
      · fun_prop
      · intro x hx; linarith [hx.1, hx.2]
    · apply ContinuousOn.log
      · fun_prop
      · intro x hx; linarith [hx.1, hx.2]
  · intro x hxint
    have hx : x ∈ Set.Ioo (-5:ℝ) 5 := by simpa only [interior_Ioo] using hxint
    have hx1 : 5 + x ≠ 0 := by linarith [hx.1, hx.2]
    have hx2 : 5 - x ≠ 0 := by linarith [hx.1, hx.2]
    -- 构造 f5 在 x 处的 HasDerivAt，导数 = (5+x)⁻¹ + (5-x)⁻¹
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (5+y)) (5+x)⁻¹ x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_const x 5).add (hasDerivAt_id x))
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (5-y)) (-(5-x)⁻¹) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hx2).comp x ((hasDerivAt_const x 5).sub (hasDerivAt_id x))
    have hd : HasDerivAt f5 ((5+x)⁻¹ + (5-x)⁻¹) x := by
      unfold f5
      convert hd1.sub hd2 using 1; ring
    rw [hd.deriv]
    have hp1 : 0 < 5 + x := by linarith [hx.1]
    have hp2 : 0 < 5 - x := by linarith [hx.2]
    positivity
