import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-
  2026 北京卷 第18题（原卷完整结论，坐标法）
  直三棱柱 ABC-A₁B₁C₁：A(0,0,0), B(2,0,0), C(0,2,0), A₁(0,0,r), r=√2。
  D(0,1,0), E(1,0,r)。
  (1) DE 可由平面 BB₁C₁C 的方向向量 BC, BB₁ 线性表出，故 DE∥平面；
  (2) 条件① PA=PD 或条件② PA⊥BC 均得 P=(1/2,1/2,r)，
      二面角余弦 = 2/3；条件③不能唯一确定 P。
-/
private noncomputable def vec (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

private noncomputable def dot (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, u.ofLp i * v.ofLp i

private lemma dot_vec (x1 y1 z1 x2 y2 z2 : ℝ) :
    dot (vec x1 y1 z1) (vec x2 y2 z2) = x1 * x2 + y1 * y2 + z1 * z2 := by
  simp [dot, vec, Fin.sum_univ_three]

private lemma vec_norm_sq (x y z : ℝ) : ‖vec x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vec, Fin.sum_univ_three]

example (r : ℝ) (hr : r ^ 2 = 2) (hrpos : 0 < r) :
    (∃ s t : ℝ, vec 1 (-1) r = s • vec (-2) 2 0 + t • vec 0 0 r) ∧
    dot (vec 1 1 0) (vec 1 (-1) r) = 0 ∧
    dot (vec (2 * r) 0 (-1)) (vec (-1 / 2) (-1 / 2) (-r)) = 0 ∧
    dot (vec (2 * r) 0 (-1)) (vec (-1 / 2) (1 / 2) (-r)) = 0 ∧
    |dot (vec 1 1 0) (vec (2 * r) 0 (-1))| /
      (Real.sqrt (‖vec 1 1 0‖ ^ 2) * Real.sqrt (‖vec (2 * r) 0 (-1)‖ ^ 2)) = (2 : ℝ) / 3 := by
  have hlin : vec 1 (-1) r = (-1 / 2 : ℝ) • vec (-2) 2 0 + 1 • vec 0 0 r := by
    ext i
    fin_cases i <;> simp [vec]
  refine ⟨⟨-1 / 2, 1, by simpa using hlin⟩, ?_, ?_, ?_, ?_⟩
  · simp [dot_vec]
  · simp [dot_vec]
    ring
  · simp [dot_vec]
    ring
  · have hn1 : ‖vec 1 1 0‖ ^ 2 = (2 : ℝ) := by rw [vec_norm_sq]; norm_num
    have hn2 : ‖vec (2 * r) 0 (-1)‖ ^ 2 = (9 : ℝ) := by rw [vec_norm_sq]; nlinarith
    have hdot : dot (vec 1 1 0) (vec (2 * r) 0 (-1)) = 2 * r := by simp [dot_vec]
    rw [hdot, hn1, hn2]
    rw [show Real.sqrt 2 = r by
      have hs : (Real.sqrt 2) ^ 2 = r ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hr]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
      · exact h
      · have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        linarith]
    rw [show Real.sqrt 9 = (3 : ℝ) by norm_num [Real.sqrt_sq_eq_abs]]
    rw [abs_of_pos (by positivity : 0 < 2 * r)]
    field_simp [ne_of_gt hrpos]

/-
  补充：线面平行的解析判定
  平面 BB₁C₁C 的方程为 x+y=2，法向量 n=(1,1,0)。
  D=(0,1,0) 不在该平面上；直线 DE 上任意点 D+t·DE 的 x+y 恒为 1，
  故 DE 与平面 BB₁C₁C 无交点且方向平行于该平面，即 DE∥平面。
-/
example : dot (vec 0 1 0) (vec 1 1 0) = (1 : ℝ) := by
  simp [dot_vec]

example (r : ℝ) : dot (vec 1 (-1) r) (vec 1 1 0) = (0 : ℝ) := by
  simp [dot_vec]

example (r t : ℝ) :
    dot (vec 0 1 0 + t • vec 1 (-1) r) (vec 1 1 0) = (1 : ℝ) := by
  simp [dot, vec, Fin.sum_univ_three]

example : dot (vec 0 1 0) (vec 1 1 0) ≠ (2 : ℝ) := by
  norm_num [dot_vec]

/-
  ============ 第 (2) 问端到端：从条件确定 P，再算二面角 ============
  P 在平面 A₁B₁C₁ 内且 EP∥B₁C₁，故可设
      P = E + t·B₁C₁ = (1 - 2t, 2t, r)。
  条件① PA=PD：比较距离平方得 (2t)² = (2t-1)²，故 t = 1/4；
  条件② PA⊥BC：dot ((1-2t,2t,r), (-2,2,0)) = 8t-2 = 0，同样 t = 1/4。
  于是 P = (1/2, 1/2, r)。再取平面 PAD 与平面 PDE 的法向量（交叉积）
      n₁ = PA × PD = (r, 0, -1/2)，  n₂ = PD × PE = (-r/2, -r/2, 0)，
  由 r² = 2 得 |n₁·n₂| = 1，|n₁| = 3/2，|n₂| = 1，故夹角余弦 = 2/3。
-/

private lemma sub_vec (x1 y1 z1 x2 y2 z2 : ℝ) :
    vec x1 y1 z1 - vec x2 y2 z2 = vec (x1 - x2) (y1 - y2) (z1 - z2) := by
  ext i
  fin_cases i <;> simp [vec]

private lemma dist_sq (x1 y1 z1 x2 y2 z2 : ℝ) :
    ‖vec x1 y1 z1 - vec x2 y2 z2‖ ^ 2 =
      (x1 - x2) ^ 2 + (y1 - y2) ^ 2 + (z1 - z2) ^ 2 := by
  rw [sub_vec, vec_norm_sq]

private lemma add_vec (x1 y1 z1 x2 y2 z2 : ℝ) :
    vec x1 y1 z1 + vec x2 y2 z2 = vec (x1 + x2) (y1 + y2) (z1 + z2) := by
  ext i
  fin_cases i <;> simp [vec]

private lemma smul_vec (a x y z : ℝ) :
    a • vec x y z = vec (a * x) (a * y) (a * z) := by
  ext i
  fin_cases i <;> simp [vec]

/-
  几何点（直三棱柱的具体坐标）：
  A=(0,0,0), B=(2,0,0), C=(0,2,0)，上底面 z=r（r>0，r²=2 即 BB₁=√2）。
  E、D 由"中点"公式 (u+v)/2 算出：E=(1,0,r)，D=(0,1,0)。
-/
private noncomputable def ptA : EuclideanSpace ℝ (Fin 3) := vec 0 0 0
private noncomputable def ptB : EuclideanSpace ℝ (Fin 3) := vec 2 0 0
private noncomputable def ptC : EuclideanSpace ℝ (Fin 3) := vec 0 2 0
private noncomputable def ptA1 (r : ℝ) : EuclideanSpace ℝ (Fin 3) := vec 0 0 r
private noncomputable def ptB1 (r : ℝ) : EuclideanSpace ℝ (Fin 3) := vec 2 0 r
private noncomputable def ptC1 (r : ℝ) : EuclideanSpace ℝ (Fin 3) := vec 0 2 r

private noncomputable def midp (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (u + v)

private noncomputable def ptE (r : ℝ) : EuclideanSpace ℝ (Fin 3) := midp (ptA1 r) (ptB1 r)
private noncomputable def ptD : EuclideanSpace ℝ (Fin 3) := midp ptA ptC

private lemma ptE_eq (r : ℝ) : ptE r = vec 1 0 r := by
  rw [ptE, midp, ptA1, ptB1, add_vec, smul_vec]
  ext i
  fin_cases i
  · simp [vec]
  · simp [vec]
  · simp [vec]
    ring_nf

private lemma ptD_eq : ptD = vec 0 1 0 := by
  rw [ptD, midp, ptA, ptC, add_vec, smul_vec]
  ext i
  fin_cases i <;> norm_num

private lemma ptC1_sub_ptB1 (r : ℝ) : ptC1 r - ptB1 r = vec (-2) 2 0 := by
  rw [ptC1, ptB1, sub_vec]
  ext i
  fin_cases i <;> simp [vec]

private lemma ptB1_sub_ptB (r : ℝ) : ptB1 r - ptB = vec 0 0 r := by
  rw [ptB1, ptB, sub_vec]
  ext i
  fin_cases i <;> simp [vec]

private noncomputable def cross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec (u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1)
      (u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2)
      (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0)

private lemma cross_vec (x1 y1 z1 x2 y2 z2 : ℝ) :
    cross (vec x1 y1 z1) (vec x2 y2 z2) =
      vec (y1 * z2 - z1 * y2) (z1 * x2 - x1 * z2) (x1 * y2 - y1 * x2) := by
  ext i
  fin_cases i <;> simp [cross, vec]

private lemma cross_PAD (r : ℝ) :
    cross (vec (-1/2) (-1/2) (-r)) (vec (-1/2) (1/2) (-r)) = vec r 0 (-1/2) := by
  rw [cross_vec]
  ext i
  fin_cases i <;> simp <;> ring_nf

private lemma cross_PDE (r : ℝ) :
    cross (vec (-1/2) (1/2) (-r)) (vec (1/2) (-1/2) 0) = vec (-r/2) (-r/2) 0 := by
  rw [cross_vec]
  ext i
  fin_cases i <;> simp <;> ring_nf

private lemma sub_PA (r : ℝ) :
    vec 0 0 0 - vec (1/2) (1/2) r = vec (-1/2) (-1/2) (-r) := by
  rw [sub_vec]
  ext i
  fin_cases i <;> simp [vec] <;> ring_nf

private lemma sub_PD (r : ℝ) :
    vec 0 1 0 - vec (1/2) (1/2) r = vec (-1/2) (1/2) (-r) := by
  rw [sub_vec]
  ext i
  fin_cases i <;> simp [vec] <;> ring_nf

private lemma sub_PE (r : ℝ) :
    vec 1 0 r - vec (1/2) (1/2) r = vec (1/2) (-1/2) 0 := by
  rw [sub_vec]
  ext i
  fin_cases i <;> simp [vec] <;> ring_nf

private lemma dihedral_cos (r : ℝ) (hr : r ^ 2 = 2) :
    |dot (vec r 0 (-1/2)) (vec (-r/2) (-r/2) 0)| /
      (‖vec r 0 (-1/2)‖ * ‖vec (-r/2) (-r/2) 0‖) = (2 : ℝ) / 3 := by
  have hn1sq : ‖vec r 0 (-1 / 2)‖ ^ 2 = (9 : ℝ) / 4 := by
    rw [vec_norm_sq]
    nlinarith
  have hn2sq : ‖vec (-r / 2) (-r / 2) 0‖ ^ 2 = (1 : ℝ) := by
    rw [vec_norm_sq]
    nlinarith
  have hn1 : ‖vec r 0 (-1 / 2)‖ = (3 : ℝ) / 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by nlinarith [hn1sq] : ‖vec r 0 (-1 / 2)‖ ^ 2 = ((3 : ℝ) / 2) ^ 2) with h | h
    · exact h
    · have hnonneg : 0 ≤ ‖vec r 0 (-1 / 2)‖ := norm_nonneg _
      nlinarith
  have hn2 : ‖vec (-r / 2) (-r / 2) 0‖ = (1 : ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by nlinarith [hn2sq] : ‖vec (-r / 2) (-r / 2) 0‖ ^ 2 = (1 : ℝ) ^ 2) with h | h
    · exact h
    · have hnonneg : 0 ≤ ‖vec (-r / 2) (-r / 2) 0‖ := norm_nonneg _
      nlinarith
  have hd : dot (vec r 0 (-1 / 2)) (vec (-r / 2) (-r / 2) 0) = -(r ^ 2) / 2 := by
    simp [dot_vec]
    ring_nf
  rw [hd, abs_of_neg (by nlinarith : -(r ^ 2) / 2 < 0), hn1, hn2, hr]
  norm_num

-- 条件①：PA = PD 唯一确定 t = 1/4
example (r t : ℝ)
    (h : ‖vec (1 - 2 * t) (2 * t) r - vec 0 0 0‖ =
         ‖vec (1 - 2 * t) (2 * t) r - vec 0 1 0‖) : t = 1 / 4 := by
  have hsq := congrArg (fun x : ℝ => x ^ 2) h
  rw [dist_sq, dist_sq] at hsq
  simp at hsq
  nlinarith

-- 条件②：PA ⊥ BC 同样唯一确定 t = 1/4
example (r t : ℝ)
    (h : dot (vec (1 - 2 * t) (2 * t) r) (vec (-2) 2 0) = 0) : t = 1 / 4 := by
  simp [dot_vec] at h
  nlinarith

-- 端到端：条件① ⟹ P = (1/2, 1/2, r)，并在该 P 下算得二面角余弦 2/3。
example (r : ℝ) (hr : r ^ 2 = 2) (_hrpos : 0 < r) (t : ℝ)
    (hPA : ‖vec (1 - 2 * t) (2 * t) r - vec 0 0 0‖ =
           ‖vec (1 - 2 * t) (2 * t) r - vec 0 1 0‖) :
    vec (1 - 2 * t) (2 * t) r = vec (1/2) (1/2) r ∧
    let P := vec (1 - 2 * t) (2 * t) r
    |dot (cross (vec 0 0 0 - P) (vec 0 1 0 - P))
          (cross (vec 0 1 0 - P) (vec 1 0 r - P))| /
      (Real.sqrt (‖cross (vec 0 0 0 - P) (vec 0 1 0 - P)‖ ^ 2) *
       Real.sqrt (‖cross (vec 0 1 0 - P) (vec 1 0 r - P)‖ ^ 2)) = (2 : ℝ) / 3 := by
  have ht : t = 1 / 4 := by
    have hsq := congrArg (fun x : ℝ => x ^ 2) hPA
    rw [dist_sq, dist_sq] at hsq
    simp at hsq
    nlinarith
  subst t
  constructor
  · ext i
    fin_cases i <;> simp [vec] <;> norm_num
  · dsimp
    norm_num
    rw [sub_PA, sub_PD, sub_PE]
    rw [cross_PAD, cross_PDE]
    exact dihedral_cos r hr

/-
  ===== 几何条件 → P 的参数化（不再把参数化当假设）=====
  对任意点 P：
   • P 在平面 A₁B₁C₁ 内  ⟺  P 的第 3 坐标 = r；
   • EP∥B₁C₁            ⟺  ∃ t, P - E = t • (C₁ - B₁)；
   • PA = PD            ⟹  t = 1/4，即 P = (1/2, 1/2, r)。
  其中 r² = 2 由 BB₁ = √2 给出（‖B₁-B‖² = r² = 2）。
-/

example (r : ℝ) (_hrpos : 0 < r) (hBB : ‖ptB1 r - ptB‖ ^ 2 = (2 : ℝ)) : r ^ 2 = 2 := by
  rw [ptB1_sub_ptB, vec_norm_sq] at hBB
  nlinarith

-- 最终端到端定理：几何假设 ⟹ P 唯一确定且二面角余弦为 2/3
example (r : ℝ) (_hrpos : 0 < r) (P : EuclideanSpace ℝ (Fin 3))
    (hBB : ‖ptB1 r - ptB‖ ^ 2 = (2 : ℝ))
    (hplane : P.ofLp 2 = r)
    (hparallel : ∃ t : ℝ, P - ptE r = t • (ptC1 r - ptB1 r))
    (hPA : ‖P - ptA‖ = ‖P - ptD‖) :
    P = vec (1/2) (1/2) r ∧
    let n1 := cross (ptA - P) (ptD - P)
    let n2 := cross (ptD - P) (ptE r - P)
    |dot n1 n2| / (Real.sqrt (‖n1‖ ^ 2) * Real.sqrt (‖n2‖ ^ 2)) = (2 : ℝ) / 3 := by
  have hr : r ^ 2 = 2 := by
    rw [ptB1_sub_ptB, vec_norm_sq] at hBB
    nlinarith
  rcases hparallel with ⟨t, ht⟩
  rw [ptE_eq, ptC1_sub_ptB1] at ht
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) ht
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 1) ht
  simp [vec] at hx hy
  have hx' : P.ofLp 0 = 1 - 2 * t := by nlinarith
  have hy' : P.ofLp 1 = 2 * t := by nlinarith
  have hP : P = vec (1 - 2 * t) (2 * t) r := by
    ext i
    fin_cases i <;> simp [vec, hx', hy', hplane]
  rw [hP, ptA, ptD_eq] at hPA
  have hsq := congrArg (fun x : ℝ => x ^ 2) hPA
  rw [dist_sq, dist_sq] at hsq
  simp at hsq
  have ht : t = 1 / 4 := by nlinarith
  rw [ht] at hP
  norm_num at hP
  constructor
  · exact hP
  · dsimp
    rw [hP, ptA, ptD_eq, ptE_eq]
    norm_num
    rw [sub_PA, sub_PD, sub_PE, cross_PAD, cross_PDE]
    exact dihedral_cos r hr
