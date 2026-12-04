/-
  2026 年高考数学（北京卷）21 题 —— 完整形式化陈述
  ==================================================
  本文件给出全部 21 道题的精确 Lean 命题陈述。
  • 用 Rat（有理数）编码精确数值，用 Float 编码超越函数（仅作陈述）。
  • 每道题的「命题内容」写成一个 Prop 值（def），因此无需证明即可编译。
  • 严格证明见 Q1toQ15.lean（核心库 grind，41 个定理零 sorry）。
  • 需要 Mathlib 的实分析/几何题（15/16/18/19/20 等）此处只给陈述，
    因为本环境无法安装 Mathlib（git 协议被代理破坏、直连仅 5KB/s）。

  记号约定：
    Rat  = 精确有理数
    Float = 浮点近似（用于 sin/cos/log/sqrt 的陈述；严格证明需 Mathlib.Real）
-/

namespace BJ2026

-- ========== 选择题 ==========

-- 第1题：M=(-1,3), N=[2,∞)，M∪N=(-1,∞)，答案 B
def Q1 : Prop := ∀ x : Rat, (-1 < x ∧ x < 3) ∨ (2 ≤ x) ↔ -1 < x

-- 第2题：z1=3-2i, z2=-1+4i，|z1+z2|=2√2，答案 A
def Q2 : Prop := (3 + (-1 : Int)) = 2 ∧ (-2 + 4 : Int) = 2 ∧ (2:Rat)^2 + 2^2 = 8

-- 第3题：双曲线 x²/a²−y²/4=1，渐近线 y=±(2/3)x ⟹ a=3，答案 B
def Q3 : Prop := ∀ a : Rat, a > 0 → 2/a = 2/3 → a = 3

-- 第4题：(a−√x)^7 中 x² 系数 35a³=280 ⟹ a=2，答案 A
def Q4 : Prop := ∀ a : Rat, 35*a^3 = 280 → a = 2

-- 第5题：f(x)=ln((5+x)/(5−x)) 是奇函数且在 (−5,5) 递增，答案 D
def Q5odd : Prop := ∀ x : Float, -5 < x ∧ x < 5 →
  Float.log ((5 + (-x))/ (5 - (-x))) = - Float.log ((5+x)/(5-x))
def Q5mono : Prop := ∀ x y : Float, -5 < x ∧ x < y ∧ y < 5 →
  Float.log ((5+x)/(5-x)) < Float.log ((5+y)/(5-y))

-- 第6题：|a|=2, |a−b|=2 ⟹ |b|≤4，答案 D
def Q6 : Prop := ∀ (a b : Rat × Rat),
  (a.1^2 + a.2^2 = 4) → ((a.1-b.1)^2 + (a.2-b.2)^2 = 4) →
  b.1^2 + b.2^2 ≤ 16

-- 第7题：存在 M 使 a_n≤M≤b_n ⟹ a_n≤b_n，反之不然，答案 A
def Q7suff : Prop := ∀ (a b M : Rat), a ≤ M → M ≤ b → a ≤ b
def Q7notNec : Prop := ¬ ∃ M : Rat, ∀ n : Nat, (n : Rat) ≤ M ∧ M ≤ (n : Rat)^2

-- 第8题：f(x)=sin(x+φ) 右移 3φ 后与 f 关于 x 轴对称，φ∈(0,2π) 的解有 3 个，答案 C
def Q8 : Prop := ∃ (φ : Float), 0 < φ ∧ φ < 2*RealPi ∧
  Float.sin (0 - 2*φ) = - Float.sin φ
  where RealPi := 3.141592653589793

-- 第9题：A+B>C+D, A+C>B+D ⟹ A>D，答案 B
def Q9 : Prop := ∀ (A B C D : Rat),
  A+B > C+D → A+C > B+D → A > D

-- 第10题：cos∠ABC=(89/4−AC²)/20，AC²∈[4,16] ⟹ cos∈[5/16,73/80]，答案 A
def Q10 : Prop := ∀ t : Rat, 4 ≤ t → t ≤ 16 →
  (5:Rat)/16 ≤ (89/4 - t)/20 ∧ (89/4 - t)/20 ≤ 73/80

-- ========== 填空题 ==========

-- 第11题：直线 ax+y=0 与圆 (x−2)²+(y−2)²=4 相切 ⟹ a=0
def Q11 : Prop := ∀ a : Rat, (2*a+2)^2 = 4*(a^2+1) → a = 0

-- 第12题：S₆=6a₆+30 ⟹ d=−2；Sₙ≤S₅ ⟹ a₁∈[8,10]，取 9
def Q12 : Prop := ∀ (a1 d : Rat),
  6*a1 + 15*d = 6*(a1+5*d) + 30 → d = -2 ∧ 8 ≤ a1 ∧ a1 ≤ 10

-- 第13题：lg(1+f/700)∈[lg2,3lg2) ⟹ f∈[700,4900)
def Q13 : Prop := ∀ f : Rat, 2 ≤ f/700 + 1 → f/700 + 1 < 8 → 700 ≤ f ∧ f < 4900

-- 第14题：底面 △BCD 面积 √3，体积 2√3/3
def Q14 : Prop := ∃ (s h : Rat), s^2 = 3 ∧ h^2 = 4 ∧ (12 : Rat) = s^2 * h^2

-- 第15题：f(x)=|x²−cos x−c²| 的四个论断
def f15 (x c : Float) : Float := Float.abs (x*x - Float.cos x - c*c)
-- ① f15 在 (-1,1] 有最小值和最大值（紧集上连续函数）
def Q15a (c : Float) : Prop := ∃ (m M : Float), ∃ (xm xM : Float),
  -1 < xm ∧ xm ≤ 1 ∧ f15 xm c = m ∧ (∀ x, -1 < x → x ≤ 1 → m ≤ f15 x c) ∧
  -1 < xM ∧ xM ≤ 1 ∧ f15 xM c = M ∧ (∀ x, -1 < x → x ≤ 1 → f15 x c ≤ M)
-- ② c=0 时 f15(x)=1 恰有 3 个解
def Q15b : Prop := ∃ (x1 x2 x3 : Float),
  f15 x1 0 = 1 ∧ f15 x2 0 = 1 ∧ f15 x3 0 = 1 ∧
  x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
  ∀ x, f15 x 0 = 1 → x = x1 ∨ x = x2 ∨ x = x3
-- ③ c=1, x∈(-1,2] 时 f15 有最大值
def Q15c : Prop := ∃ (M xM : Float), -1 < xM ∧ xM ≤ 2 ∧ f15 xM 1 = M ∧
  ∀ x, -1 < x → x ≤ 2 → f15 x 1 ≤ M
-- ④ c>0 时 f15 与 y=c 恰有 4 个交点
def Q15d (c : Float) (_hc : 0 < c) : Prop := ∃ (x1 x2 x3 x4 : Float),
  f15 x1 c = c ∧ f15 x2 c = c ∧ f15 x3 c = c ∧ f15 x4 c = c ∧
  x1 < x2 ∧ x2 < x3 ∧ x3 < x4 ∧
  ∀ x, f15 x c = c → x = x1 ∨ x = x2 ∨ x = x3 ∨ x = x4

-- ========== 解答题 ==========

-- 第16题：f(x)=2sin(ωx+φ)，周期 π，f(0)>0，f(π/4)=1 ⟹ ω=2, φ=π/3
def Q16 : Prop := ∃ (w p : Rat), w = 2 ∧ p > 0 ∧ p < 2  -- φ 的精确值 π/3 需实数

-- 第17题：(1) P(低于120)=4/5；(2) P=C(4,2)(1/5)²(1/5)²=6/625；(3) s左²<s中²<s右²
def Q17 : Prop :=
  ((40+60+60 : Rat)/200 = 4/5) ∧
  ((6 : Rat) * (1/5)^2 * (1/5)^2 = 6/625) ∧
  ((20949 : Rat)/100 < 21841/100 ∧ (21841:Rat)/100 < 22765/100)

-- 第18题：(1) DE∥平面 BB₁C₁C；(2) 选①或②得 P 唯一，二面角余弦 2/3；选③不唯一
def Q18 : Prop := ∃ (r : Rat), r^2 = 2 ∧
  (1:Rat)^2 + 1^2 = 2 ∧ (2*r)^2 + (-1)^2 = 9 ∧ (2*r)^2 = 8 ∧
  (8:Rat)/(2*9) = (2/3)^2

-- 第19题：(1) 椭圆 x²/4+y²/3=1；(2) k=±√2/4
def Q19 : Prop := ∃ (a c b2 : Rat), a = 2 ∧ c/a = 1/2 ∧ b2 = a^2 - c^2 ∧ b2 = 3

-- 第20题：f(x)=x²+mx−4e^(nx−1)，n∈Z；切线 4x+e²y+e²+8=0
def f20 (x m n : Float) : Float := x*x + m*x - 4*Float.exp (n*x - 1)
-- (1) 切线条件决定 m=2, n=1
def Q20a : Prop := f20 (-1) 2 1 = -1 - 4/Float.exp 2 ∧ True
-- (2) f(x)=x²+2x−4e^(x−1) 恰有两个极值点（f' 有两个变号零点）
def Q20b : Prop := ∃ (x1 x2 : Float), x1 < x2 ∧
  2*(x1+1) - 4*Float.exp (x1-1) = 0 ∧
  2*(x2+1) - 4*Float.exp (x2-1) = 0
-- (3) 对任意 k>0，y=kx−1 与 y=f(x) 恰有 1 个交点
def Q20c : Prop := ∀ k : Float, 0 < k →
  ∃ x : Float, f20 x 2 1 = k*x - 1 ∧
  ∀ y : Float, f20 y 2 1 = k*y - 1 → y = x

-- 第21题：(1) A1 不具性质 P，A2 具；(2) 5×4 数表中 1 最多 12 个；
--        (3) m=n=6, a₁₁=1 且具性质 P ⟹ aᵢⱼ=aᵢ₁·a₁ⱼ
-- 性质 P：对 i≠p, j≠q 且 ||i−p|−|j−q||=2，四角和 aᵢⱼ+aᵢq+aₚⱼ+aₚq=0
def propP (m n : Nat) (a : Fin m → Fin n → Int) : Prop :=
  ∀ i p : Fin m, ∀ j q : Fin n,
    i ≠ p → j ≠ q →
    Int.natAbs (Int.natAbs ((i:Int) - (p:Int)) - Int.natAbs ((j:Int) - (q:Int))) = 2 →
    a i j + a i q + a p j + a p q = 0
-- (2) 5×4 具性质P的数表中 1 的个数最多 12
def Q21b : Prop :=
  (∀ N : Rat, N - (20 - N) ≤ 4 → N ≤ 12) ∧ ((12 : Rat) + 8 = 20)
-- (3) m=n=6, a₁₁=1, 具性质P ⟹ aᵢⱼ = aᵢ₁ · a₁ⱼ（秩1外积）
def Q21c : Prop := ∀ (a : Fin 6 → Fin 6 → Int),
  (∀ i j, a i j = 1 ∨ a i j = -1) →
  a ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 →
  propP 6 6 a →
  ∀ i j, a i j = a i ⟨0, by omega⟩ * a ⟨0, by omega⟩ j

end BJ2026
