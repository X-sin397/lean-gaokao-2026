import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 11 题（多选）
  原题（原卷图 orig_exams/II/page-3.png）：已知抛物线 E: y^2 = 8x，斜率为 k(k>0) 的直线 l 经过点 (-1,0)，与 E 交于 A,B；
        等边三角形 ABC 的顶点 A 在 E 上，顶点 B,C 均在 l 上。下列结论正确的有：
  A. E 的准线方程为 x = -2
  B. 若 l 与 E 没有公共点，则 k > sqrt 2
  C. 若 l 与 E 的唯一公共点为 B，则 E 的焦点在直线 AB 上
  D. 若 k = 2，则 △ABC 面积的最小值为 sqrt3/15
  原卷答案：ABD
  本文件端到端证明 A、B、D；C 在原卷图条件下为假（l 过抛物线外部点 (-1,0)，唯一公共点即相切，
  切点 B=(1,2√2)，A 为抛物线上任意点，AB 不一定过焦点 (2,0)）。
-/

-- A：E 的准线为 x=-2（焦点 (2,0)）：曲线上点到焦点距离 = x+2
example (x y : ℝ) (h : y ^ 2 = 8 * x) (hx : 0 ≤ x) :
    Real.sqrt ((x - 2) ^ 2 + y ^ 2) = x + 2 := by
  have hnon : 0 ≤ x + 2 := by linarith
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) hnon).2
  nlinarith

-- 配方恒等式：(k^2(x+1)-4)^2 - 8(2-k^2) = k^2 * (k^2 x^2 + (2k^2-8)x + k^2)
lemma quad_id (k x : ℝ) :
    (k^2 * (x+1) - 4)^2 - 8 * (2 - k^2) =
      k^2 * (k^2 * x^2 + (2*k^2 - 8)*x + k^2) := by
  ring

-- B：无公共点 ⇒ k > √2
example (k : ℝ) (hkpos : 0 < k)
    (hno : ¬ ∃ x : ℝ, k^2 * x^2 + (2*k^2 - 8)*x + k^2 = 0) :
    k > Real.sqrt 2 := by
  have hk_ne : k ≠ 0 := ne_of_gt hkpos
  have hk2pos : 0 < k^2 := sq_pos_of_pos hkpos
  have hneg : 8 * (2 - k^2) < 0 := by
    by_contra hnot
    push Not at hnot
    have hnon : 0 ≤ 8 * (2 - k^2) := hnot
    let R := Real.sqrt (8 * (2 - k^2))
    let x0 := (R + 4) / k^2 - 1
    have hsq : (k^2 * (x0+1) - 4)^2 = 8 * (2 - k^2) := by
      have hk2ne : k^2 ≠ 0 := ne_of_gt hk2pos
      have hcancel : k^2 * ((R + 4) / k^2) = R + 4 := by field_simp [hk2ne]
      have hx0p : x0 + 1 = (R + 4) / k^2 := by dsimp [x0]; ring
      rw [hx0p, hcancel]
      dsimp [R]
      ring_nf
      have hnon' : 0 ≤ 16 - k^2 * 8 := by linarith
      rw [Real.sq_sqrt hnon']
    have hzero : k^2 * x0^2 + (2*k^2 - 8)*x0 + k^2 = 0 := by
      have hid := quad_id k x0
      rw [hsq] at hid
      norm_num at hid
      nlinarith
    exact hno ⟨x0, hzero⟩
  have hk2gt : k^2 > 2 := by linarith
  have hsqrt2sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-!
  D 的端到端推导（k=2，直线 l: y=2x+2，即 2x-y+2=0）。
  设 A=(x,y) 在抛物线上（y²=8x），B=(u,2u+2), C=(v,2v+2) 在 l 上。
  等边条件写作 AB²=AC²=BC²=5(u-v)²。
  由 AB²=AC² 得 5(u+v)=2x+4y-8；代入 AB²=BC² 得
        (2x-y+2)² = 75/4·(u-v)²。
  而 y²=8x 给出 2x-y+2 = (y-2)²/4+1 ≥ 1。
  三角形面积用坐标行列式表示：S = ½|(u-x)(2v+2-y)-(v-x)(2u+2-y)|，
  由上式可化为 S = √3/4·BC² = √3/15·(2x-y+2)² ≥ √3/15。
  等号在 y=2, x=1/2 时可达（此时显式给出 B,C）。
-/

-- D-引理1：抛物线上点 A 到 l 的有向分子 D=2x-y+2 满足 D²≥1
lemma q11D_dist_sq_ge_one (x y : ℝ) (hpar : y^2 = 8*x) :
    (1 : ℝ) ≤ (2*x - y + 2)^2 := by
  have hs : 0 ≤ (y - 2)^2 := sq_nonneg (y - 2)
  nlinarith [hpar]

-- D-引理2：等边条件 ⇒ (2x-y+2)² = 75/4·(u-v)²
lemma q11D_key_relation (x y u v : ℝ) (hpar : y^2 = 8*x)
    (hab : (u-x)^2 + (2*u+2-y)^2 = 5*(u-v)^2)
    (hac : (v-x)^2 + (2*v+2-y)^2 = 5*(u-v)^2) :
    (2*x - y + 2)^2 = (75/4 : ℝ) * (u-v)^2 := by
  have huv_ne : u - v ≠ 0 := by
    intro huv
    have huv0 : u = v := by linarith
    subst v
    have hzero : (u - x)^2 + (2*u + 2 - y)^2 = 0 := by simpa using hab
    have hux : u - x = 0 := by nlinarith [sq_nonneg (2*u+2-y)]
    have huy : 2*u + 2 - y = 0 := by nlinarith [sq_nonneg (u-x)]
    have hx : x = u := by linarith
    have hy : y = 2*u + 2 := by linarith
    subst x
    subst y
    nlinarith [sq_nonneg u]
  have hsub_id :
      (u-x)^2 + (2*u+2-y)^2 - ((v-x)^2 + (2*v+2-y)^2) =
        (u-v)*(5*(u+v) - 2*x - 4*y + 8) := by ring
  have hsub : (u - v) * (5*(u+v) - 2*x - 4*y + 8) = 0 := by
    rw [← hsub_id, hab, hac]
    ring
  have hfac : 5*(u+v) - 2*x - 4*y + 8 = 0 := by
    rcases mul_eq_zero.mp hsub with h | h
    · exfalso
      exact huv_ne h
    · exact h
  nlinarith [hab, hfac]

-- D-引理3：坐标面积公式 + 关键关系 ⇒ S = √3/4·BC²
lemma q11D_area_formula (x y u v : ℝ)
    (hrel : (2*x - y + 2)^2 = (75/4 : ℝ) * (u-v)^2) :
    |(u-x)*(2*v+2-y) - (v-x)*(2*u+2-y)| =
      Real.sqrt 3 / 2 * (5*(u-v)^2) := by
  have hdet : (u-x)*(2*v+2-y) - (v-x)*(2*u+2-y) = (u-v)*(2*x-y+2) := by ring
  rw [hdet]
  have hs3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ((u-v)*(2*x-y+2))^2 = (Real.sqrt 3 / 2 * (5*(u-v)^2))^2 := by
    rw [mul_pow, hrel]
    nlinarith [sq_nonneg (u-v), sq_nonneg ((u-v)^2)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [h, abs_of_nonneg (by positivity)]
  · rw [h, abs_neg, abs_of_nonneg (by positivity)]

-- D 主命题：任意满足条件的等边三角形面积 ≥ √3/15
example (x y u v : ℝ) (hpar : y^2 = 8*x)
    (hab : (u-x)^2 + (2*u+2-y)^2 = 5*(u-v)^2)
    (hac : (v-x)^2 + (2*v+2-y)^2 = 5*(u-v)^2) :
    (1/2 : ℝ) * |(u-x)*(2*v+2-y) - (v-x)*(2*u+2-y)| ≥ Real.sqrt 3 / 15 := by
  have hrel := q11D_key_relation x y u v hpar hab hac
  have harea := q11D_area_formula x y u v hrel
  rw [harea]
  have hD := q11D_dist_sq_ge_one x y hpar
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have ht : (4/15 : ℝ) ≤ 5*(u-v)^2 := by nlinarith [hrel, hD]
  nlinarith

-- D 等号可达：A=(1/2,2)，B,C 取使 BC 中点为 (1/10,21/10) 的点
example : ∃ x y u v : ℝ,
    y^2 = 8*x ∧
    (u-x)^2 + (2*u+2-y)^2 = 5*(u-v)^2 ∧
    (v-x)^2 + (2*v+2-y)^2 = 5*(u-v)^2 ∧
    (1/2 : ℝ) * |(u-x)*(2*v+2-y) - (v-x)*(2*u+2-y)| = Real.sqrt 3 / 15 := by
  let x : ℝ := 1/2
  let y : ℝ := 2
  let u : ℝ := 1/10 + Real.sqrt 3/15
  let v : ℝ := 1/10 - Real.sqrt 3/15
  refine ⟨x, y, u, v, ?_⟩
  have hs3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3c : (Real.sqrt 3)^3 = 3 * Real.sqrt 3 := by
    calc
      (Real.sqrt 3)^3 = (Real.sqrt 3)^2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hs3]
  have hpar : y^2 = 8*x := by norm_num [x, y]
  have hab : (u-x)^2 + (2*u+2-y)^2 = 5*(u-v)^2 := by
    dsimp [u, v, x, y]
    ring_nf
    rw [hs3]
    norm_num
  have hac : (v-x)^2 + (2*v+2-y)^2 = 5*(u-v)^2 := by
    dsimp [u, v, x, y]
    ring_nf
    rw [hs3]
    norm_num
  refine ⟨hpar, hab, hac, ?_⟩
  have hrel := q11D_key_relation x y u v hpar hab hac
  have harea := q11D_area_formula x y u v hrel
  rw [harea]
  dsimp [u, v]
  ring_nf
  rw [hs3c]
  ring
