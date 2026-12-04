import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-
  2026 北京卷 第14题（端到端证明）

  三棱锥 A-BCD：AB=AC=AD=2√2，BD=BC=2，DC=2√3。
  结论：底面积 = √3，体积 = 2√3/3。

  六条边长以「平方距离」形式给出（边长为非负数，故等价）：
    BD²=4, BC²=4, DC²=12；AB²=AC²=AD²=8。
  取坐标系使 D=(-√3,0,0), C=(√3,0,0), B=(0,1,0)，
  此时 BD²=BC²=4、DC²=12 自动成立（见下方三个引理）。
  设 A=(x,y,z) 为未知点，由 AB²=AC²=AD²=8 解出 x=0、y=-1、z²=4，
  因而 A 到底面所在平面 z=0 的距离 |z|=2（不硬编码为假设）。
  底面积用叉积模长的一半算得 √3；体积用混合积绝对值除以 6 算得 2√3/3。
-/

noncomputable section

abbrev Point := Fin 3 → ℝ

-- 两点间距离的平方（边长平方的坐标表达）
def sqDist (P Q : Point) : ℝ :=
  (P 0 - Q 0)^2 + (P 1 - Q 1)^2 + (P 2 - Q 2)^2

-- 向量差
def subP (P Q : Point) : Point := fun i => P i - Q i

-- 三维叉积
def cross (u v : Point) : Point :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

-- 向量模长的平方
def norm2 (u : Point) : ℝ := u 0^2 + u 1^2 + u 2^2

-- 三角形面积 = |叉积| / 2
def triArea (P Q R : Point) : ℝ :=
  Real.sqrt (norm2 (cross (subP Q P) (subP R P))) / 2

-- 三阶行列式（混合积）
def det3 (u v w : Point) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

-- 四面体体积 = |混合积| / 6
def tetraVol (A B C D : Point) : ℝ :=
  |det3 (subP B D) (subP C D) (subP A D)| / 6

-- 底面三点的坐标：BD=BC=2，DC=2√3（即 BD²=BC²=4，DC²=12）
def Dpt : Point := ![-Real.sqrt 3, 0, 0]
def Cpt : Point := ![Real.sqrt 3, 0, 0]
def Bpt : Point := ![0, 1, 0]

-- 底面三边条件由坐标自动满足
example : sqDist Bpt Dpt = 4 := by
  dsimp [sqDist, Bpt, Dpt]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

example : sqDist Bpt Cpt = 4 := by
  dsimp [sqDist, Bpt, Cpt]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

example : sqDist Dpt Cpt = 12 := by
  dsimp [sqDist, Dpt, Cpt]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-
  主定理：给定侧面三边 AB=AC=AD=2√2（平方为 8），
  推出底面面积 √3 与体积 2√3/3。
-/
example (A : Point)
    (hAB : sqDist A Bpt = 8)
    (hAC : sqDist A Cpt = 8)
    (hAD : sqDist A Dpt = 8) :
    triArea Bpt Cpt Dpt = Real.sqrt 3 ∧
    tetraVol A Bpt Cpt Dpt = 2 * Real.sqrt 3 / 3 := by
  have hs3 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

  -- 由 AB²=AC² 得 x=0；再由 AC²=AB² 得 y=-1；最后由 AD²=8 得 z²=4
  have hx : A 0 = 0 := by
    dsimp [sqDist, Bpt, Cpt, Dpt] at hAB hAC hAD
    nlinarith
  have hy : A 1 = -1 := by
    dsimp [sqDist, Bpt, Cpt, Dpt] at hAB hAC hAD
    nlinarith
  have hzsq : (A 2)^2 = 4 := by
    dsimp [sqDist, Bpt, Cpt, Dpt] at hAB hAC hAD
    nlinarith
  -- 高 = |z| = 2（由 z²=4 推出，非假设）
  have hzabs : |A 2| = 2 := by
    have hzsq' : (A 2)^2 = (2 : ℝ)^2 := by nlinarith
    have hz : A 2 = 2 ∨ A 2 = -2 := sq_eq_sq_iff_eq_or_eq_neg.mp hzsq'
    rcases hz with hz | hz
    · rw [hz]; norm_num
    · rw [hz]; norm_num

  constructor
  · -- 底面积：叉积模长 / 2 = √3
    dsimp [triArea, cross, subP, norm2, Bpt, Cpt, Dpt]
    ring_nf
    rw [show √3 ^ 2 * 4 = (2 * Real.sqrt 3)^2 by nlinarith]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)]
    ring
  · -- 体积：|混合积| / 6 = 2√3/3
    dsimp [tetraVol, det3, subP, Bpt, Cpt, Dpt]
    rw [hx, hy]
    ring_nf
    rw [abs_neg, abs_mul, abs_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 3)]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hzabs]
    ring
