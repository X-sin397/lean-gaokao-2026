import Mathlib.Tactic

/-
  2026 天津卷 第9题（原卷答案 D，离心率 4/3）
  双曲线 x²/a²-y²/b²=1，左焦点 F(-c,0)，右顶点 A(a,0)，P(x,y) 在双曲线上，
  |FA|=|FP|=a+c，∠FAP=30°。
  由余弦定理，|AP|²=3(a+c)²（即下证中的 hAP）；
  与 |FP|²=(a+c)² 相减得 x=-(a+3c)/2，代回得 y²=3(a+c)²/4。
  代入双曲线方程（b²=c²-a²），令 u=c/a>1，化简得 3u²-u-4=0，故 u=4/3。
-/

-- 核心代数步骤：由几何推出的坐标关系代入双曲线方程，解出离心率
example (a c : ℝ) (ha : 0 < a) (hc : a < c)
    (x y : ℝ)
    (hFP : (x + c)^2 + y^2 = (a + c)^2)
    (hAP : (x - a)^2 + y^2 = 3 * (a + c)^2)
    (hhyper : x^2 / a^2 - y^2 / (c^2 - a^2) = 1) : c / a = 4 / 3 := by
  have hx : x = -(a + 3*c)/2 := by
    nlinarith [hFP, hAP]
  have hy2 : y^2 = 3 * (a + c)^2 / 4 := by
    rw [hx] at hFP
    nlinarith [hFP]
  have hcpos : 0 < c := lt_trans ha hc
  have hden : c^2 - a^2 ≠ 0 := by
    have hprod : 0 < (c - a) * (c + a) := mul_pos (sub_pos.mpr hc) (add_pos hcpos ha)
    nlinarith
  rw [hx, hy2] at hhyper
  field_simp [ha.ne', hden] at hhyper
  have hf : 3*c*(c+a)^2*(3*c - 4*a) = 0 := by nlinarith [hhyper]
  have h3c4a : 3*c - 4*a = 0 := by
    rcases mul_eq_zero.mp hf with hleft | hright
    · exfalso
      have hpos : 0 < 3*c*(c+a)^2 := by positivity
      nlinarith
    · exact hright
  field_simp [ha.ne']
  nlinarith
