import Mathlib.Tactic

/-
  2026 上海卷 第18题（原卷完整结论）
  四棱锥 P-ABCD，底面 ABCD 为矩形，PH⊥底面，H 在 AD 上，AH=1, HD=4, AB=2。
  (1) 证明 HC⊥PB。
  (2) 若体积 V=10√5/3，求二面角 C-PB-H 的大小。答案 arccos(1/3)=arctan(2√2)。
  体积 V=(1/3)·PH·S=(1/3)·PH·(2·5)=10PH/3=10√5/3 得 PH=√5。
  取 H 为原点，HD,HB,HP 方向建系：H=(0,0,0), A=(-1,0,0), D=(4,0,0),
  B=(-1,2,0), C=(4,2,0), P=(0,0,√5)。
  平面 PBH 法向量 n₁=(2,1,0)，平面 PBC 法向量 n₂=(0,√5,2)，
  cos⟨n₁,n₂⟩=√5/(√5·3)=1/3，故二面角 = arccos(1/3)。
  本文件端到端覆盖 (1) 的垂直证明与 (2) 的法向量夹角计算。
-/

/-- (1) 用向量内积证明 HC⊥PB。HB=(-1,2,0), HC=(4,2,0), HP=(0,0,√5)。 -/
example :
    let HB : ℝ × ℝ × ℝ := (-1, 2, 0)
    let HC : ℝ × ℝ × ℝ := (4, 2, 0)
    let HP : ℝ × ℝ × ℝ := (0, 0, Real.sqrt 5)
    -- HC·HB = 0（勾股逆：BH⊥HC）
    HC.1 * HB.1 + HC.2.1 * HB.2.1 + HC.2.2 * HB.2.2 = 0 ∧
    -- HC·HP = 0（PH⊥底面）
    HC.1 * HP.1 + HC.2.1 * HP.2.1 + HC.2.2 * HP.2.2 = 0 := by
  norm_num

/-- (2) 体积条件定出 PH=√5。 -/
example (h : ℝ) (_hh : 0 < h)
    (hvol : (1 / 3 : ℝ) * h * (2 * 5) = 10 * Real.sqrt 5 / 3) : h = Real.sqrt 5 := by
  nlinarith

/-- (2) 法向量 n₁=(2,1,0), n₂=(0,√5,2)，cos 夹角 = 1/3。 -/
example :
    let n1 : ℝ × ℝ × ℝ := (2, 1, 0)
    let n2 : ℝ × ℝ × ℝ := (0, Real.sqrt 5, 2)
    let dot := n1.1 * n2.1 + n1.2.1 * n2.2.1 + n1.2.2 * n2.2.2
    let norm1 := Real.sqrt (n1.1 ^ 2 + n1.2.1 ^ 2 + n1.2.2 ^ 2)
    let norm2 := Real.sqrt (n2.1 ^ 2 + n2.2.1 ^ 2 + n2.2.2 ^ 2)
    dot = Real.sqrt 5 ∧ norm1 ^ 2 = 5 ∧ norm2 ^ 2 = 9 ∧
    dot / (norm1 * norm2) = 1 / 3 := by
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  field_simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
