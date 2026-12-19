import Mathlib.Tactic

/-
  2026 上海卷 第14题（原卷完整结论，选择题）
  A、B 为相互独立事件，C 表示"事件 A、B 中至少有一件发生"，则 C̄ =
  A. A∩B   B. A∪B   C. Ā∩B̄   D. Ā∪B̄
  答案 C。
  "至少一件发生"即 C = A∪B，由德摩根律 C̄ = (A∪B)ᶜ = Ā∩B̄。
-/
example {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  simp
