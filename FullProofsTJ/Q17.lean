import Mathlib.Tactic

/-
  2026 天津卷 第17题
  长方体 ABCD-A₁B₁C₁D₁ 中 AB=2, AA₁=3, AD=4, A₁E=3ED₁, 2C₁F=FC。
  取 D 为原点不便，改取 A(0,0,0), B(2,0,0), D(0,4,0), A₁(0,0,3)：
    C(2,4,0), C₁(2,4,3), D₁(0,4,3)，
    E=A₁ + 3/4(D₁-A₁) = (0,3,3)，F=C₁ + 1/3(C-C₁) = (2,4,2)。
  (1) BD=(-2,4,0) 与 CE=(-2,-1,3)、CF=(0,0,2) 均垂直，故 BD⊥面CEF。
  (2) 面CEF 法向量 (1,-2,0)，面AEF 法向量 (1,-1,1)，夹角余弦 = 3/(√5·√3)=√15/5。
  (3) 四面体 A-CEF 体积 = |det(AC,AE,AF)|/6 = 12/6 = 2。
-/

-- (1) BD 与面 CEF 的两条方向向量垂直
example : dotProduct (![-2,4,0] : Fin 3 → ℝ) ![-2,-1,3] = 0 ∧
    dotProduct (![-2,4,0] : Fin 3 → ℝ) ![0,0,2] = 0 := by
  norm_num [dotProduct, Fin.sum_univ_three]

-- (2) 两平面夹角余弦
example : |dotProduct (![1,-2,0] : Fin 3 → ℝ) ![1,-1,1]| /
    (Real.sqrt (dotProduct (![1,-2,0] : Fin 3 → ℝ) ![1,-2,0]) *
     Real.sqrt (dotProduct (![1,-1,1] : Fin 3 → ℝ) ![1,-1,1])) = Real.sqrt 15/5 := by
  norm_num [dotProduct, Fin.sum_univ_three]
  have hs : Real.sqrt 5 * Real.sqrt 3 = Real.sqrt 15 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  rw [hs]
  have hsq : (Real.sqrt 15)^2 = (15:ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 15 := Real.sqrt_pos.2 (by norm_num)
  field_simp [ne_of_gt hpos]
  nlinarith

-- (3) 体积：V = |AC·(AE×AF)|/6
example :
    let AC : Fin 3 → ℝ := ![2,4,0]
    let AE : Fin 3 → ℝ := ![0,3,3]
    let AF : Fin 3 → ℝ := ![2,4,2]
    let cr : Fin 3 → ℝ := ![AE 1*AF 2 - AE 2*AF 1, AE 2*AF 0 - AE 0*AF 2, AE 0*AF 1 - AE 1*AF 0]
    |dotProduct AC cr| / 6 = 2 := by
  norm_num [dotProduct, Fin.sum_univ_three]
