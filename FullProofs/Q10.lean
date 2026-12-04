import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

/-
  2026 北京卷 第10题（端到端形式化）
  摇杆机构：A、B 为定点，C、D 为动点，满足 AD = 1，CD = 3，BC = 5/2，AB = 4。
  求 cos∠ABC 的取值范围，答案 [5/16, 73/80]（闭区间）。

  建模：在欧氏平面 EuclideanSpace ℝ (Fin 2) 中取点 A B C D。
  夹角用向量内积表示：cos∠ABC = ⟨A-B, C-B⟩ / (‖A-B‖ · ‖C-B‖)。

  证明链（所有中间结论均由几何前提推出，不硬编码）：
    (1) 两次三角不等式给出 2 ≤ AC ≤ 4，从而 AC² ∈ [4,16]；
    (2) 向量恒等式 ‖u-v‖² = ‖u‖² + ‖v‖² - 2⟨u,v⟩ 结合余弦定义，
        推出余弦定理 cos∠ABC = (AB² + BC² - AC²) / (2·AB·BC)；
    (3) 代入 AC² ∈ [4,16]，得 cos∠ABC ∈ [5/16, 73/80]。
-/

example
    (A B C D : EuclideanSpace ℝ (Fin 2))
    (hAD : dist A D = 1)
    (hCD : dist C D = 3)
    (hBC : dist B C = (5 : ℝ) / 2)
    (hAB : dist A B = 4) :
    (5 : ℝ) / 16 ≤ inner ℝ (A - B) (C - B) / (dist A B * dist B C) ∧
    inner ℝ (A - B) (C - B) / (dist A B * dist B C) ≤ 73 / 80 := by
  -- (1a) AC ≤ AD + DC = 4：把 AC 写成 (A-D) + (D-C) 再用三角不等式
  have hAC_le : dist A C ≤ 4 := by
    calc
      dist A C = ‖A - C‖ := by rw [dist_eq_norm]
      _ = ‖(A - D) + (D - C)‖ := by rw [show A - C = (A - D) + (D - C) by abel]
      _ ≤ ‖A - D‖ + ‖D - C‖ := norm_add_le _ _
      _ = dist A D + dist D C := by rw [← dist_eq_norm, ← dist_eq_norm]
      _ = dist A D + dist C D := by rw [dist_comm D C]
      _ = 4 := by rw [hAD, hCD]; norm_num
  -- (1b) CD ≤ CA + AD 给出 3 ≤ AC + 1，即 AC ≥ 2
  have hCD_le : dist C D ≤ dist A C + dist A D := by
    calc
      dist C D = ‖C - D‖ := by rw [dist_eq_norm]
      _ = ‖(C - A) + (A - D)‖ := by rw [show C - D = (C - A) + (A - D) by abel]
      _ ≤ ‖C - A‖ + ‖A - D‖ := norm_add_le _ _
      _ = dist C A + dist A D := by rw [← dist_eq_norm, ← dist_eq_norm]
      _ = dist A C + dist A D := by rw [dist_comm C A]
  have hAC_ge : 2 ≤ dist A C := by linarith
  have hnn : 0 ≤ dist A C := dist_nonneg
  have hACsq_ge : 4 ≤ (dist A C)^2 := by nlinarith
  have hACsq_le : (dist A C)^2 ≤ 16 := by nlinarith
  -- (2) 记 u = BA, v = BC，由 ‖u-v‖² 展开推出内积（余弦定理）
  let u : EuclideanSpace ℝ (Fin 2) := A - B
  let v : EuclideanSpace ℝ (Fin 2) := C - B
  have hu_norm : ‖u‖ = 4 := by
    dsimp [u]
    rw [← dist_eq_norm, hAB]
  have hv_norm : ‖v‖ = (5 : ℝ) / 2 := by
    dsimp [v]
    rw [← dist_eq_norm, dist_comm C B, hBC]
  have hdiff : u - v = A - C := by
    dsimp [u, v]
    abel
  have h1 : ‖u - v‖ = dist A C := by
    rw [hdiff, ← dist_eq_norm]
  have h2 : inner ℝ (u - v) (u - v) = ‖u‖^2 - 2 * inner ℝ u v + ‖v‖^2 := by
    rw [inner_sub_sub_self, real_inner_comm u v, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  have h3 : inner ℝ (u - v) (u - v) = (dist A C)^2 := by
    rw [real_inner_self_eq_norm_sq, h1]
  have huv : inner ℝ u v = (‖u‖^2 + ‖v‖^2 - (dist A C)^2) / 2 := by
    nlinarith [h2, h3]
  have hcos : inner ℝ u v / (dist A B * dist B C) = (89 / 4 - (dist A C)^2) / 20 := by
    rw [hAB, hBC, huv, hu_norm, hv_norm]
    ring
  -- (3) 代入 AC² ∈ [4,16] 得到最终区间
  constructor
  · rw [show inner ℝ (A - B) (C - B) / (dist A B * dist B C) =
        inner ℝ u v / (dist A B * dist B C) by rfl, hcos]
    linarith
  · rw [show inner ℝ (A - B) (C - B) / (dist A B * dist B C) =
        inner ℝ u v / (dist A B * dist B C) by rfl, hcos]
    linarith
