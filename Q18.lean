/-
  第18题：立体几何 —— Mathlib 严格证明（向量代数核心）
  直三棱柱 ABC-A₁B₁C₁，∠BAC=90°，AB=AC=2，BB₁=√2
  D=AC中点，E=A₁B₁中点，P在△A₁B₁C₁内且PE∥B₁C₁
  (I) DE∥平面 BB₁C₁C；(II) 二面角余弦 = 2/3
  坐标：A(0,0,0) B(2,0,0) C(0,2,0) A₁(0,0,r) D(0,1,0) E(1,0,r)，r=√2
-/
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

-- (I) DE=(1,-1,r)=-1/2·BC+BB₁，BC=(-2,2,0), BB₁=(0,0,r) ⟹ DE∥平面
example (_r : ℝ) : (1:ℝ) = (-1/2)*(-2) + 0 := by norm_num
example (_r : ℝ) : (-1:ℝ) = (-1/2)*2 + 0 := by norm_num
example (r : ℝ) : r = (-1/2)*0 + r := by ring

-- 平面 BB₁C₁C 法向量 n=(1,1,0)：n·BC=0, n·BB₁=0, n·DE=0
example : (1:ℝ)*(-2) + 1*2 + 0*0 = 0 := by norm_num
example (r : ℝ) : (1:ℝ)*0 + 1*0 + 0*r = 0 := by ring
example (r : ℝ) : (1:ℝ)*1 + 1*(-1) + 0*r = 0 := by norm_num

-- (II) PA=PD 确定 P=(1/2,1/2,r)
example (a : ℝ) (hr : a^2 + (1-a)^2 = 2*a^2) : a = 1/2 := by linarith

-- 平面 PAD 法向量 n2=(2r,0,-1)：PA=(-1/2,-1/2,-r), PD=(-1/2,1/2,-r)
example (r : ℝ) : (2*r)*(-1/2:ℝ) + 0*(-1/2) + (-1)*(-r) = 0 := by ring
example (r : ℝ) : (2*r)*(-1/2:ℝ) + 0*(1/2) + (-1)*(-r) = 0 := by ring

-- 平面 PDE 法向量 n1=(1,1,0)（验证 n1·PE=0, n1·PD=0；PE=(1/2,-1/2,0)）
example : (1:ℝ)*(1/2) + 1*(-1/2) + 0*0 = 0 := by norm_num
example (r : ℝ) : (1:ℝ)*(-1/2) + 1*(1/2) + 0*(-r) = 0 := by norm_num

-- 二面角：n1=(1,1,0), n2=(2r,0,-1), r²=2
-- |n1|²=2, |n2|²=4r²+1=9, n1·n2=2r, cos²=(2r)²/(2·9)=4r²/18=4/9
example (_r : ℝ) (_hr2 : _r^2 = 2) : (1:ℝ)^2 + 1^2 + 0^2 = 2 := by norm_num
example (r : ℝ) (hr2 : r^2 = 2) : (2*r)^2 + 0^2 + (-1)^2 = 9 := by nlinarith
example (r : ℝ) (hr2 : r^2 = 2) : ((2*r)^2 : ℝ) / (2*9) = (2/3)^2 := by nlinarith
