import Mathlib.Tactic

/-
  2026 天津卷 第14题（原卷答案：第一空 2；第二空 [1,3]）
  已知 |a|=a·b=1，|b|>1（原卷 analysis-3.png 确为 |b|>1），c=λa+μb。
  第一空：a+b-c=0 时与 a 作内积得 λ+μ=2。
  第二空：令 v=b-a，则 a·v=0，|v|²=|b|²-1>0；
    d=a+b-c=(2-λ-μ)a+(1-μ)v，|d|²=(2-λ-μ)²+(1-μ)²|v|²=1，
    故 (2-λ-μ)²≤1，即 1≤λ+μ≤3；端点与内部均可取到。
-/

-- 第一空
example (a0 a1 b0 b1 lam mu : ℝ)
    (ha : a0^2 + a1^2 = 1)
    (hab : a0*b0 + a1*b1 = 1)
    (_hb : 1 < b0^2 + b1^2)
    (hzero0 : ((1-lam)*a0 + (1-mu)*b0) = 0)
    (hzero1 : ((1-lam)*a1 + (1-mu)*b1) = 0) : lam + mu = 2 := by
  have hdot : (1-lam)*(a0^2+a1^2) + (1-mu)*(a0*b0+a1*b1) = 0 := by
    calc
      (1-lam)*(a0^2+a1^2) + (1-mu)*(a0*b0+a1*b1)
          = a0*((1-lam)*a0+(1-mu)*b0) + a1*((1-lam)*a1+(1-mu)*b1) := by ring
      _ = 0 := by rw [hzero0, hzero1]; ring
  rw [ha, hab] at hdot
  nlinarith

-- 第二空：必要性
example (a0 a1 b0 b1 lam mu : ℝ)
    (ha : a0^2 + a1^2 = 1)
    (hab : a0*b0 + a1*b1 = 1)
    (hb : 1 < b0^2 + b1^2)
    (hd : ((1-lam)*a0 + (1-mu)*b0)^2 + ((1-lam)*a1 + (1-mu)*b1)^2 = 1) :
    1 ≤ lam + mu ∧ lam + mu ≤ 3 := by
  let v0 : ℝ := b0 - a0
  let v1 : ℝ := b1 - a1
  have hav : a0*v0 + a1*v1 = 0 := by dsimp [v0, v1]; nlinarith
  have hvv : v0^2 + v1^2 = (b0^2 + b1^2) - 1 := by dsimp [v0, v1]; nlinarith
  have hvvpos : 0 < v0^2 + v1^2 := by nlinarith
  have hdexpr : ((2-lam-mu)*a0 + (1-mu)*v0)^2 + ((2-lam-mu)*a1 + (1-mu)*v1)^2 = 1 := by
    dsimp [v0, v1]
    nlinarith [hd]
  have hform : ((2-lam-mu)*a0 + (1-mu)*v0)^2 + ((2-lam-mu)*a1 + (1-mu)*v1)^2
      = (2-lam-mu)^2 * (a0^2+a1^2) + 2*(2-lam-mu)*(1-mu)*(a0*v0+a1*v1)
        + (1-mu)^2*(v0^2+v1^2) := by ring
  have hdexpr2 : (2-lam-mu)^2 + (1-mu)^2 * (v0^2+v1^2) = 1 := by
    rw [hform, ha, hav] at hdexpr
    nlinarith [hdexpr]
  have hnonneg : 0 ≤ (1-mu)^2 * (v0^2+v1^2) :=
    mul_nonneg (sq_nonneg (1-mu)) (le_of_lt hvvpos)
  have hsq_le : (2-lam-mu)^2 ≤ 1 := by nlinarith
  constructor
  · nlinarith [sq_nonneg (lam + mu - 1), sq_nonneg (lam + mu - 3)]
  · nlinarith [sq_nonneg (lam + mu - 1), sq_nonneg (lam + mu - 3)]

-- 第二空：可达性（对给定 |v|>0 与任意 s∈[1,3] 构造 λ,μ）
example (v0 v1 : ℝ) (hvvpos : 0 < v0^2 + v1^2) (s : ℝ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    ∃ lam mu : ℝ, lam + mu = s ∧ (2-lam-mu)^2 + (1-mu)^2*(v0^2+v1^2) = 1 := by
  have hinner : 0 ≤ 1 - (2-s)^2 := by
    nlinarith [sq_nonneg (s - 1), sq_nonneg (s - 3)]
  let t : ℝ := Real.sqrt (1 - (2-s)^2) / Real.sqrt (v0^2 + v1^2)
  refine ⟨s - 1 - t, 1 + t, by ring, ?_⟩
  have hs_sq : (Real.sqrt (1 - (2-s)^2))^2 = 1 - (2-s)^2 := Real.sq_sqrt hinner
  have hv_sq : (Real.sqrt (v0^2 + v1^2))^2 = v0^2 + v1^2 := Real.sq_sqrt (le_of_lt hvvpos)
  have hv_ne : Real.sqrt (v0^2 + v1^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hvvpos)
  dsimp [t]
  field_simp [hv_ne]
  nlinarith
