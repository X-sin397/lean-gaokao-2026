import Mathlib.Tactic

/-
  2026 新高考 I 卷 第8题（原卷核对：U 中 64 点去掉 P(1,1,1)，X=x1+x2+x3）
  由对称性，U 上坐标和为 0，去掉 (1,1,1) 后总和为 -3，共 63 点，E(X) = -3/63 = -1/21，答案 A。
-/
private def coord : Fin 4 → ℤ := ![-2, -1, 1, 2]

private def pts : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.erase ((2 : Fin 4), (2 : Fin 4), (2 : Fin 4))

private def Xval (t : Fin 4 × Fin 4 × Fin 4) : ℤ :=
  coord t.1 + coord t.2.1 + coord t.2.2

example : pts.card = 63 := by
  native_decide

example : pts.sum (fun t => Xval t) = -3 := by
  native_decide

example : (pts.sum (fun t => (Xval t : ℚ))) / 63 = -(1 : ℚ) / 21 := by
  native_decide
