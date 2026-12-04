import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 800000

noncomputable section

/-
  2026 北京卷 第19题（第(2)问端到端证明）
  椭圆顶点 (2,0)，离心率 1/2 ⟹ x²/4 + y²/3 = 1。
  过 A(1,1) 斜率 k (k≠±1) 的直线交椭圆于 B、C；
  B 关于 y=x 的对称点 D=(y₁,x₁)，DC 交 y=x 于 Q=(q,q)。
  面积差 |S△ABQ − S△ACQ| = 5/8 推出 |k²−1|=(4k²+3)/4，
  进而 k²=1/8，k=±√2/4。

  本文件中面积条件不再是假设：它由「B,C 在直线上、B,C 在椭圆上、
  Q 在 DC 上」这三条几何条件（以及面积的行列式定义）完整推出。
  唯一保留的"外部事实"是 B≠C（两个交点不同）与 k≠±1（题设）。
-/

example (a b c : ℝ) (ha : 0 < a) (hvert : a = 2) (he : c / a = 1 / 2)
    (hrel : c ^ 2 = a ^ 2 - b ^ 2) : b ^ 2 = 3 := by
  subst a
  have hc : c = 1 := by linarith
  subst c
  nlinarith

example (x y : ℝ) (h : x ^ 2 / 4 + y ^ 2 / 3 = 1) : 3 * x ^ 2 + 4 * y ^ 2 = 12 := by
  field_simp at h ⊢
  nlinarith

example (k : ℝ) :
    (8 * k * (k - 1)) ^ 2 - 4 * (4 * k ^ 2 + 3) * (4 * k ^ 2 - 8 * k - 8) =
      48 * (3 * k ^ 2 + 2 * k + 2) := by
  ring

example (k : ℝ) : 0 < 3 * k ^ 2 + 2 * k + 2 := by
  nlinarith [sq_nonneg (3 * k + 1)]

/-- 三角形面积：顶点 A=(1,1)、B=(x,y)、Q=(q,q)，用行列式（有向面积取绝对值）定义 -/
def triArea (x y q : ℝ) : ℝ := |(x - 1) * (q - 1) - (y - 1) * (q - 1)| / 2

/-
  端到端主定理：
  hy1,hy2  —— B、C 在过 A(1,1) 斜率为 k 的直线上；
  hell1,hell2 —— B、C 在椭圆 x²/4+y²/3=1 上；
  hxne —— B、C 是两个不同交点；
  hQcol —— Q=(q,q) 与 D=(y₁,x₁)、C=(x₂,y₂) 共线（Q 在 DC 上，且 Q 在 y=x 上）；
  harea —— |S△ABQ − S△ACQ| = 5/8。
  结论：k = √2/4 或 k = −√2/4。
-/
example (k : ℝ) (hk1 : k ≠ 1) (_hkm1 : k ≠ -1)
    (x1 x2 y1 y2 q : ℝ)
    (hy1 : y1 = 1 + k * (x1 - 1))
    (hy2 : y2 = 1 + k * (x2 - 1))
    (hell1 : x1 ^ 2 / 4 + y1 ^ 2 / 3 = 1)
    (hell2 : x2 ^ 2 / 4 + y2 ^ 2 / 3 = 1)
    (hxne : x1 ≠ x2)
    (hQcol : (q - y1) * (y2 - x1) - (q - x1) * (x2 - y1) = 0)
    (harea : |triArea x1 y1 q - triArea x2 y2 q| = 5 / 8) :
    k = Real.sqrt 2 / 4 ∨ k = -Real.sqrt 2 / 4 := by
  -- ① 联立直线与椭圆：把 y=1+k(x−1) 代入 x²/4+y²/3=1
  have hq1 : (4 * k ^ 2 + 3) * x1 ^ 2 + 8 * k * (1 - k) * x1 + (4 * k ^ 2 - 8 * k - 8) = 0 := by
    rw [hy1] at hell1
    field_simp at hell1
    nlinarith
  have hq2 : (4 * k ^ 2 + 3) * x2 ^ 2 + 8 * k * (1 - k) * x2 + (4 * k ^ 2 - 8 * k - 8) = 0 := by
    rw [hy2] at hell2
    field_simp at hell2
    nlinarith
  -- 判别式恒正，保证直线与椭圆恒有两个不同交点
  have hdisc : (8 * k * (1 - k)) ^ 2 - 4 * (4 * k ^ 2 + 3) * (4 * k ^ 2 - 8 * k - 8) =
      48 * (3 * k ^ 2 + 2 * k + 2) := by
    ring
  have hdisc_pos : 0 < (8 * k * (1 - k)) ^ 2 - 4 * (4 * k ^ 2 + 3) * (4 * k ^ 2 - 8 * k - 8) := by
    rw [hdisc]
    nlinarith [sq_nonneg (3 * k + 1)]
  have hApos : 0 < 4 * k ^ 2 + 3 := by nlinarith [sq_nonneg k]
  have hAne : 4 * k ^ 2 + 3 ≠ 0 := ne_of_gt hApos
  have hxne' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hxne
  -- ② 韦达关系：两式相减得 (x₁−x₂)(A(x₁+x₂)+B)=0，用 x₁≠x₂ 消去
  have hlin : (4 * k ^ 2 + 3) * (x1 + x2) + 8 * k * (1 - k) = 0 := by
    have hsub : (x1 - x2) * ((4 * k ^ 2 + 3) * (x1 + x2) + 8 * k * (1 - k)) = 0 := by
      nlinarith [hq1, hq2]
    exact (mul_eq_zero.mp hsub).resolve_left hxne'
  have hsum : x1 + x2 = -8 * k * (1 - k) / (4 * k ^ 2 + 3) := by
    field_simp [hAne]
    linarith
  have hprod : x1 * x2 = (4 * k ^ 2 - 8 * k - 8) / (4 * k ^ 2 + 3) := by
    have hlin2 : (4 * k ^ 2 + 3) * x2 = -8 * k * (1 - k) - (4 * k ^ 2 + 3) * x1 := by
      linarith [hlin]
    have hmul : (4 * k ^ 2 + 3) * x1 * x2 =
        -8 * k * (1 - k) * x1 - (4 * k ^ 2 + 3) * x1 ^ 2 := by
      calc
        (4 * k ^ 2 + 3) * x1 * x2 = x1 * ((4 * k ^ 2 + 3) * x2) := by ring
        _ = x1 * (-8 * k * (1 - k) - (4 * k ^ 2 + 3) * x1) := by rw [hlin2]
        _ = -8 * k * (1 - k) * x1 - (4 * k ^ 2 + 3) * x1 ^ 2 := by ring
    have hpp : (4 * k ^ 2 + 3) * x1 * x2 = 4 * k ^ 2 - 8 * k - 8 := by
      nlinarith [hmul, hq1]
    field_simp [hAne]
    convert hpp using 1 <;> ring
  -- 记 uᵢ = xᵢ−1，则 u₁+u₂、u₁u₂ 是与 k 有关的有理式
  have hu_sum : (x1 - 1) + (x2 - 1) = -2 * (4 * k + 3) / (4 * k ^ 2 + 3) := by
    rw [show (x1 - 1) + (x2 - 1) = (x1 + x2) - 2 by ring, hsum]
    field_simp [hAne]
    ring
  have hu_prod : (x1 - 1) * (x2 - 1) = -5 / (4 * k ^ 2 + 3) := by
    rw [show (x1 - 1) * (x2 - 1) = x1 * x2 - (x1 + x2) + 1 by ring, hprod, hsum]
    field_simp [hAne]
    ring
  have hu_prod_neg : (x1 - 1) * (x2 - 1) < 0 := by
    rw [hu_prod]
    exact div_neg_of_neg_of_pos (by norm_num) hApos
  -- ③ 由 Q=(q,q)、D=(y₁,x₁)、C=(x₂,y₂) 共线推出 (q−1)(u₁+u₂)=(k+1)u₁u₂
  --    这里没有假设 Q 的坐标公式，Q 的坐标关系完全由共线条件推出。
  have hcol' : (k - 1) * ((q - 1) * ((x1 - 1) + (x2 - 1)) -
      (k + 1) * (x1 - 1) * (x2 - 1)) = 0 := by
    rw [hy1, hy2] at hQcol
    nlinarith [hQcol]
  have hkm1' : k - 1 ≠ 0 := sub_ne_zero.mpr hk1
  have hqeq : (q - 1) * ((x1 - 1) + (x2 - 1)) = (k + 1) * (x1 - 1) * (x2 - 1) := by
    have hX := (mul_eq_zero.mp hcol').resolve_left hkm1'
    linarith
  -- ④ 面积化简：两个三角形以 AQ 为公共底（在 y=x 上），
  --    S△ABQ = |q−1|·|1−k|·|u₁|/2，S△ACQ = |q−1|·|1−k|·|u₂|/2。
  have hsabs : |(q - 1) * ((x1 - 1) + (x2 - 1))| = |k + 1| * (5 / (4 * k ^ 2 + 3)) := by
    rw [hqeq]
    rw [show (k + 1) * (x1 - 1) * (x2 - 1) = (k + 1) * ((x1 - 1) * (x2 - 1)) by ring, hu_prod]
    rw [abs_mul]
    congr 1
    rw [abs_div, abs_of_neg (by norm_num : (-5 : ℝ) < 0), abs_of_pos hApos]
    ring
  have hu_abs : |(|x1 - 1| - |x2 - 1|)| = |(x1 - 1) + (x2 - 1)| := by
    apply abs_eq_abs.mpr
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have hsq1 : |x1 - 1| ^ 2 = (x1 - 1) ^ 2 := sq_abs (x1 - 1)
    have hsq2 : |x2 - 1| ^ 2 = (x2 - 1) ^ 2 := sq_abs (x2 - 1)
    have hmul : |x1 - 1| * |x2 - 1| = -((x1 - 1) * (x2 - 1)) := by
      rw [← abs_mul, abs_of_neg hu_prod_neg]
    nlinarith
  have htri1 : triArea x1 y1 q = |q - 1| * |1 - k| * |x1 - 1| / 2 := by
    rw [triArea, hy1]
    rw [show (x1 - 1) * (q - 1) - (1 + k * (x1 - 1) - 1) * (q - 1) =
        (q - 1) * (1 - k) * (x1 - 1) by ring]
    rw [abs_mul, abs_mul]
  have htri2 : triArea x2 y2 q = |q - 1| * |1 - k| * |x2 - 1| / 2 := by
    rw [triArea, hy2]
    rw [show (x2 - 1) * (q - 1) - (1 + k * (x2 - 1) - 1) * (q - 1) =
        (q - 1) * (1 - k) * (x2 - 1) by ring]
    rw [abs_mul, abs_mul]
  have hsabs' : |q - 1| * |(x1 - 1) + (x2 - 1)| = |k + 1| * (5 / (4 * k ^ 2 + 3)) := by
    rw [← abs_mul, hsabs]
  have hkabs : |k + 1| * |1 - k| = |k ^ 2 - 1| := by
    rw [← abs_mul, show (k + 1) * (1 - k) = -(k ^ 2 - 1) by ring, abs_neg]
  have hdiff : |(|q - 1| * |1 - k| * |x1 - 1| / 2 -
      |q - 1| * |1 - k| * |x2 - 1| / 2)| =
      (|q - 1| * |1 - k| / 2) * |(|x1 - 1| - |x2 - 1|)| := by
    have hCnonneg : 0 ≤ |q - 1| * |1 - k| / 2 := by positivity
    rw [show |q - 1| * |1 - k| * |x1 - 1| / 2 - |q - 1| * |1 - k| * |x2 - 1| / 2 =
        (|q - 1| * |1 - k| / 2) * (|x1 - 1| - |x2 - 1|) by ring]
    rw [abs_mul, abs_of_nonneg hCnonneg]
  rw [htri1, htri2, hdiff, hu_abs] at harea
  have harea2 : (|q - 1| * |(x1 - 1) + (x2 - 1)|) * |1 - k| / 2 = 5 / 8 := by
    convert harea using 1; ring
  rw [hsabs'] at harea2
  have harea' : (5 / 2) * |k ^ 2 - 1| / (4 * k ^ 2 + 3) = 5 / 8 := by
    rw [← hkabs]
    have htmp : (5 / 2) * (|k + 1| * |1 - k|) / (4 * k ^ 2 + 3) =
        |k + 1| * (5 / (4 * k ^ 2 + 3)) * |1 - k| / 2 := by
      field_simp [hAne]
    rw [htmp]
    exact harea2
  -- ⑤ 由面积条件解出 |k²−1|=(4k²+3)/4，再解出 k²=1/8
  have hgoal : |k ^ 2 - 1| = (4 * k ^ 2 + 3) / 4 := by
    have hh := harea'
    field_simp [hAne] at hh ⊢
    nlinarith
  have hk2 : k ^ 2 = 1 / 8 := by
    by_cases hle : k ^ 2 ≤ 1
    · have hnonpos : k ^ 2 - 1 ≤ 0 := by linarith
      have habs : |k ^ 2 - 1| = 1 - k ^ 2 := by
        rw [abs_of_nonpos hnonpos]
        ring
      rw [habs] at hgoal
      nlinarith
    · have hpos : 0 < k ^ 2 - 1 := by linarith
      have habs : |k ^ 2 - 1| = k ^ 2 - 1 := by rw [abs_of_pos hpos]
      rw [habs] at hgoal
      nlinarith
  -- ⑥ 开方得到 k=±√2/4
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt 2 / 4) ^ 2 = (1 / 8 : ℝ) := by nlinarith
  have heq : k ^ 2 = (Real.sqrt 2 / 4) ^ 2 := by rw [hk2, ht]
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp heq with hk | hk
  · exact Or.inl hk
  · right
    rw [hk]
    ring

example (k : ℝ) (h : k ^ 2 = 1 / 8) :
    k = Real.sqrt 2 / 4 ∨ k = -Real.sqrt 2 / 4 := by
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt 2 / 4) ^ 2 = (1 / 8 : ℝ) := by nlinarith
  have heq : k ^ 2 = (Real.sqrt 2 / 4) ^ 2 := by rw [h, ht]
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp heq with hk | hk
  · exact Or.inl hk
  · right
    rw [hk]
    ring
