import Mathlib.Tactic

/-
  2026 上海卷 第10题（原卷完整结论）
  k ∈ ℝ，向量 a,b,c 两两不平行，且 a+3b ∥ b+c，2a+kc ∥ b+c，求 k。答案 −6。
  设 a+3b = m(b+c)，2a+kc = n(b+c)。由第一式 a=(m−3)b+mc，
  代入第二式并用 b,c 不平行（线性无关、可作基底）得系数对应相等：
  m−3 = n/2，m = (n−k)/2，消去 m,n 得 k = −6。
  这里用 ℝ×ℝ 坐标与行列式 det(b,c) ≠ 0 严格表述"b,c 不平行"。
-/
example (a b c : ℝ × ℝ) (k : ℝ)
    (hdet : b.1 * c.2 - b.2 * c.1 ≠ 0)
    (h1 : ∃ m : ℝ, a.1 + 3 * b.1 = m * (b.1 + c.1) ∧ a.2 + 3 * b.2 = m * (b.2 + c.2))
    (h2 : ∃ n : ℝ, 2 * a.1 + k * c.1 = n * (b.1 + c.1) ∧ 2 * a.2 + k * c.2 = n * (b.2 + c.2)) :
    k = -6 := by
  rcases h1 with ⟨m, h1x, h1y⟩
  rcases h2 with ⟨n, h2x, h2y⟩
  let A : ℝ := 2 * m - 6 - n
  let B : ℝ := 2 * m - n + k
  have eq1 : A * b.1 + B * c.1 = 0 := by
    dsimp [A, B]
    nlinarith
  have eq2 : A * b.2 + B * c.2 = 0 := by
    dsimp [A, B]
    nlinarith
  have hdetA : A * (b.1 * c.2 - b.2 * c.1) = (A * b.1 + B * c.1) * c.2 - (A * b.2 + B * c.2) * c.1 := by
    ring_nf
  have hdetB : B * (b.1 * c.2 - b.2 * c.1) = (A * b.2 + B * c.2) * b.1 - (A * b.1 + B * c.1) * b.2 := by
    ring_nf
  have hA : A = 0 := by
    have hz : A * (b.1 * c.2 - b.2 * c.1) = 0 := by
      rw [hdetA, eq1, eq2]
      ring_nf
    exact (mul_eq_zero.mp hz).resolve_right hdet
  have hB : B = 0 := by
    have hz : B * (b.1 * c.2 - b.2 * c.1) = 0 := by
      rw [hdetB, eq1, eq2]
      ring_nf
    exact (mul_eq_zero.mp hz).resolve_right hdet
  dsimp [A, B] at hA hB
  linarith
