import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
  2026 新高考 II 卷 第 16 题（解答题，15 分）
  原题：如图，三棱锥 A-BCD 中，点 E 在 BD 上，AE ⊥ CE，AE ⊥ DE，CD ⊥ AD。
  (1) 证明：CD ⊥ AB；
  (2) 若 DE=2，BE=1，AE=√2，CD=2√3，求直线 AD 与平面 ABC 所成角的正弦值。
  原卷答案：(1) CD⊥AB；(2) √6/3。

  (1) 在实内积空间中严格推出 inner (C-D) (A-B) = 0。
  (2) 用坐标模型（由垂直条件与长度唯一确定，至多差一个刚体运动）
      E=(0,0,0), D=(2,0,0), B=(-1,0,0), A=(0,√2,0), C=(2,0,2√3)，
      验证全部条件后算得 sin² = 2/3，即 sin = √6/3。
-/

-- ============ 第 (1) 问 ============
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D P : E)
    (hAE_CE : inner ℝ (A - P) (C - P) = 0)
    (hAE_DE : inner ℝ (A - P) (D - P) = 0)
    (hCD_AD : inner ℝ (C - D) (A - D) = 0)
    (hP_BD : ∃ t : ℝ, B - P = t • (D - P)) :
    inner ℝ (C - D) (A - B) = 0 := by
  rcases hP_BD with ⟨t, ht⟩
  have hAE_CD : inner ℝ (A - P) (C - D) = 0 := by
    have hrep : C - D = (C - P) - (D - P) := by abel
    rw [hrep, inner_sub_right, hAE_CE, hAE_DE]
    ring
  have hCD_DE : inner ℝ (C - D) (D - P) = 0 := by
    have hrep : A - D = (A - P) - (D - P) := by abel
    rw [hrep, inner_sub_right] at hCD_AD
    rw [real_inner_comm] at hAE_CD
    rw [hAE_CD] at hCD_AD
    linarith
  have hAB : A - B = (A - P) - t • (D - P) := by
    rw [show A - B = (A - P) - (B - P) by abel, ht]
  rw [hAB, inner_sub_right, inner_smul_right]
  rw [real_inner_comm] at hAE_CD
  rw [hAE_CD]
  rw [hCD_DE]
  ring

-- ============ 第 (2) 问 ============
abbrev V3 := Fin 3 → ℝ

def dot (u v : V3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def norm2 (u : V3) : ℝ := dot u u
def cross (u v : V3) : V3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

noncomputable section

def Ep : V3 := ![0, 0, 0]
def Dp : V3 := ![2, 0, 0]
def Bp : V3 := ![-1, 0, 0]
def Ap : V3 := ![0, Real.sqrt 2, 0]
def Cp : V3 := ![2, 0, 2 * Real.sqrt 3]

def diff (P Q : V3) : V3 := fun i => P i - Q i

lemma sq_s2 : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
lemma sq_s3 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

example : norm2 (diff Dp Ep) = 4 := by dsimp [norm2, dot, diff, Dp, Ep]; norm_num
example : norm2 (diff Bp Ep) = 1 := by dsimp [norm2, dot, diff, Bp, Ep]; norm_num
example : norm2 (diff Ap Ep) = 2 := by dsimp [norm2, dot, diff, Ap, Ep]; nlinarith [sq_s2]
example : norm2 (diff Cp Dp) = 12 := by
  dsimp [norm2, dot, diff, Cp, Dp]; nlinarith [sq_s3]
example : dot (diff Ap Ep) (diff Cp Ep) = 0 := by dsimp [dot, diff, Ap, Ep, Cp]; ring
example : dot (diff Ap Ep) (diff Dp Ep) = 0 := by dsimp [dot, diff, Ap, Ep, Dp]; ring
example : dot (diff Cp Dp) (diff Ap Dp) = 0 := by
  dsimp [dot, diff, Cp, Dp, Ap]; nlinarith [sq_s2]

example : (dot (diff Dp Ap) (cross (diff Bp Ap) (diff Cp Ap)))^2 =
    (2/3 : ℝ) * norm2 (diff Dp Ap) * norm2 (cross (diff Bp Ap) (diff Cp Ap)) := by
  dsimp [dot, diff, cross, norm2, Ap, Bp, Cp, Dp]
  nlinarith [sq_s2, sq_s3]

example : Real.sqrt (2/3 : ℝ) = Real.sqrt 6 / 3 := by
  have h6 : (Real.sqrt 6)^2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnon : 0 ≤ (2/3 : ℝ) := by norm_num
  apply (Real.sqrt_eq_iff_mul_self_eq hnon (by positivity)).2
  nlinarith [Real.sqrt_nonneg 6]
