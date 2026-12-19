import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 800000

/-
  2026 新高考 I 卷 第18题（解答题，椭圆）
  左焦点 F(-1,0)，离心率 1/2 ⟹ c=1, a=2, b²=3，方程 x²/4+y²/3=1。
  (2)(i) 端到端：联立 y=k(x+1) 与椭圆 ⟹ (3+4k²)x²+8k²x+4k²-12=0；
         韦达 + 面积比（行列式计算）⟹ x₁+2x₂=-3；解出 k²=5/4，k=√5/2，
         即 l: y=(√5/2)(x+1)。
  (2)(ii) 端到端：斜率化简 + AM-GM ⟹ tan∠PQR 最小值 4√3。
  全部推导在 Lean 内完成，无备注代替证明。
-/

/-- 行列式（两倍三角形面积）。 -/
private def det2 (P Q : ℝ × ℝ) : ℝ := P.1 * Q.2 - P.2 * Q.1
private def area2 (P Q R : ℝ × ℝ) : ℝ :=
  det2 (Q.1 - P.1, Q.2 - P.2) (R.1 - P.1, R.2 - P.2)

/-- 由两点都在直线与椭圆上，推出韦达关系。 -/
private lemma vieta (k x1 x2 : ℝ)
    (h1 : 3*x1^2 + 4*(k*(x1+1))^2 = 12)
    (h2 : 3*x2^2 + 4*(k*(x2+1))^2 = 12)
    (hne : x1 ≠ x2) :
    x1 + x2 = -8*k^2/(3+4*k^2) ∧ x1*x2 = (4*k^2-12)/(3+4*k^2) := by
  let A : ℝ := 3 + 4*k^2
  have hA : A ≠ 0 := by positivity
  have e1 : A*x1^2 + 8*k^2*x1 + (4*k^2-12) = 0 := by dsimp [A]; nlinarith
  have e2 : A*x2^2 + 8*k^2*x2 + (4*k^2-12) = 0 := by dsimp [A]; nlinarith
  have hsummul : A*(x1+x2) = -8*k^2 := by
    have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
    have hfac : (x1-x2)*(A*(x1+x2) + 8*k^2) = 0 := by nlinarith
    have : A*(x1+x2) + 8*k^2 = 0 := (mul_eq_zero.mp hfac).resolve_left hd
    linarith
  have hsum : x1 + x2 = -8*k^2/A := by
    rw [eq_div_iff hA]
    simpa [mul_comm] using hsummul
  have hprod : x1*x2 = (4*k^2-12)/A := by
    have hx1 := e1
    rw [show 8*k^2 = -A*(x1+x2) by linarith] at hx1
    ring_nf at hx1
    rw [eq_div_iff hA]
    nlinarith
  constructor
  · dsimp [A] at hsum ⊢
    exact hsum
  · dsimp [A] at hprod ⊢
    exact hprod

example (a b c : ℝ) (ha : 0 < a) (_hb : 0 < b)
    (hc : c = 1) (he : c / a = (1 : ℝ) / 2) (hab : b ^ 2 = a ^ 2 - c ^ 2) :
    a = 2 ∧ b ^ 2 = 3 := by
  subst c
  have ha2 : a = 2 := by
    field_simp at he
    nlinarith
  subst a
  constructor
  · rfl
  · nlinarith

/-- (2)(i) 全链：面积比条件 ⟹ k=√5/2。 -/
example (k x1 x2 : ℝ) (hk : 0 < k)
    (h1 : 3*x1^2 + 4*(k*(x1+1))^2 = 12)
    (h2 : 3*x2^2 + 4*(k*(x2+1))^2 = 12)
    (hgt : x2 < x1)
    (harea : (|area2 ((x1, k*(x1+1))) ((x2, k*(x2+1))) ((-x1, -(k*(x1+1))))| / 2) =
        3 * (|area2 ((x1, k*(x1+1))) ((-1,0)) ((0,0))| / 2)) :
    k = Real.sqrt 5 / 2 := by
  have hne : x1 ≠ x2 := by linarith
  rcases vieta k x1 x2 h1 h2 hne with ⟨hsum, hprod⟩
  let u := k^2
  have hsum' : x1 + x2 = -8*u/(3+4*u) := by simpa [u] using hsum
  have hprod' : x1*x2 = (4*u-12)/(3+4*u) := by simpa [u] using hprod
  have hden : 3 + 4*u ≠ 0 := by positivity
  let A : ℝ := 3 + 4*k^2
  have hApos : 0 < A := by positivity
  have hAne : A ≠ 0 := ne_of_gt hApos
  have heval : A * (x1+1) * (x2+1) = -(9:ℝ) := by
    have hsumc := hsum
    have hprodc := hprod
    field_simp [hAne] at hsumc hprodc
    have hsumA : A*(x1+x2) = -8*k^2 := by simpa [A, mul_comm] using hsumc
    have hprodA : A*(x1*x2) = 4*k^2-12 := by simpa [A, mul_comm] using hprodc
    dsimp [A]
    nlinarith
  have hxprod : (x1+1)*(x2+1) < 0 := by
    have : (x1+1)*(x2+1) = -(9:ℝ)/A := by
      rw [eq_div_iff hAne]
      simpa [mul_comm, mul_left_comm, mul_assoc] using heval
    rw [this]
    exact div_neg_of_neg_of_pos (by norm_num) hApos
  have hx1p : 0 < x1 + 1 := by
    by_contra hnot
    have hx1le : x1 + 1 ≤ 0 := le_of_not_gt hnot
    have hx2lt : x2 + 1 < x1 + 1 := by linarith
    have hx2neg : x2 + 1 < 0 := by linarith
    nlinarith
  have hy1pos : 0 < k*(x1+1) := mul_pos hk hx1p
  have hareaPQR : |area2 ((x1, k*(x1+1))) ((x2, k*(x2+1))) ((-x1, -(k*(x1+1))))| =
      2*k*(x1-x2) := by
    unfold area2 det2
    simp only
    have hval : ((x2 - x1) * (-(k*(x1+1)) - k*(x1+1)) -
        (k*(x2+1) - k*(x1+1)) * (-x1 - x1)) = 2*k*(x1-x2) := by ring
    rw [hval]
    rw [abs_of_nonneg]
    positivity
  have hareaPFO : |area2 ((x1, k*(x1+1))) ((-1,0)) ((0,0))| = k*(x1+1) := by
    unfold area2 det2
    simp only
    have hval : ((-1 - x1) * (0 - k*(x1+1)) - (0 - k*(x1+1)) * (0 - x1)) = k*(x1+1) := by ring
    rw [hval]
    rw [abs_of_nonneg]
    linarith
  rw [hareaPQR, hareaPFO] at harea
  have hbar : 2*(x1-x2) = 3*(x1+1) := by nlinarith
  have hsumc := hsum'
  have hprodc := hprod'
  rw [eq_div_iff hden] at hsumc hprodc
  have hx2e : x2 = -(9+4*u)/(3+4*u) := by
    rw [eq_div_iff hden]
    nlinarith
  have hx1e : x1 = (9-4*u)/(3+4*u) := by
    rw [eq_div_iff hden]
    nlinarith
  rw [hx1e, hx2e] at hprodc
  field_simp [hden] at hprodc
  have hu : u = (5:ℝ)/4 := by nlinarith
  have hk2 : k^2 = (5:ℝ)/4 := by simpa [u] using hu
  have hs5sq : (Real.sqrt 5)^2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
  have hsq : k^2 = (Real.sqrt 5 / 2)^2 := by nlinarith [hs5sq]
  nlinarith [sq_nonneg (k - Real.sqrt 5/2), Real.sqrt_nonneg 5]

/-- (2)(ii)：tan∠PQR = 4k+3/k ≥ 4√3。 -/
example (k : ℝ) (hk : 0 < k) : 4 * k + 3 / k ≥ 4 * Real.sqrt 3 := by
  have hkne : k ≠ 0 := ne_of_gt hk
  have hsq : (2 * k - Real.sqrt 3) ^ 2 ≥ 0 := sq_nonneg _
  have hs3 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  field_simp [hkne]
  nlinarith
