import Mathlib.Tactic

/-
  2026 上海卷 第4题（原卷完整结论）
  事件 A 和事件 B 互斥，P(A)=0.2, P(B)=0.5，求 P(A∪B)。答案 0.7。
  互斥即 P(A∩B)=0，由加法公式 P(A∪B)=P(A)+P(B)=0.7。
  这里用有限可加概率的抽象公理化（非负、归一、互斥可加）严格表述。
-/

structure FinProb (α : Type*) where
  P : Set α → ℝ
  hnonneg : ∀ s, 0 ≤ P s
  huniv : P Set.univ = 1
  hadd : ∀ s t, Disjoint s t → P (s ∪ t) = P s + P t

example {α : Type*} (μ : FinProb α) (A B : Set α)
    (hd : Disjoint A B) (hA : μ.P A = 0.2) (hB : μ.P B = 0.5) :
    μ.P (A ∪ B) = 0.7 := by
  rw [μ.hadd A B hd, hA, hB]
  norm_num
