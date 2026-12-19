import Mathlib.Tactic

/-
  2026 天津卷 第13题（原卷答案 8/27，37/64）
  袋中 1 红（编号0）、2 黄（编号1,2）、3 白（编号3,4,5），有放回取 3 次。
  样本空间为 Fin 3 → Fin 6，共 6^3=216 个等可能结果。
  三次都没取到黄球：每次 4 种非黄选择，共 4^3=64 种，概率 64/216=8/27。
  在上述条件下至少取到一次红球：64 - 3^3 = 37 种，条件概率 37/64。
-/
example : Fintype.card (Fin 3 → Fin 6) = 216 := by native_decide

example : (Finset.univ.filter (fun f : Fin 3 → Fin 6 => ∀ i, f i ≠ 1 ∧ f i ≠ 2)).card = 64 := by
  native_decide

example : (Finset.univ.filter (fun f : Fin 3 → Fin 6 =>
    (∀ i, f i ≠ 1 ∧ f i ≠ 2) ∧ (∃ i, f i = 0))).card = 37 := by
  native_decide

example : (64 : ℚ) / 216 = 8/27 := by norm_num

example : (37 : ℚ) / 64 = 37/64 := by norm_num
