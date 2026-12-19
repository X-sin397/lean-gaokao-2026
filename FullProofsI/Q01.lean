import Mathlib.Tactic

/-
  2026 新高考 I 卷 第1题（原卷核对：样本数据 6,8,4,5,12 的中位数）
  排序后为 4,5,6,8,12，中位数 = 6，答案 B。
-/
private def median5 (l : List ℕ) : ℕ :=
  match l.mergeSort (fun a b => decide (a ≤ b)) with
  | [_, _, m, _, _] => m
  | _ => 0

example : median5 [6, 8, 4, 5, 12] = 6 := by
  native_decide

example : (List.mergeSort [6, 8, 4, 5, 12] (fun a b => decide (a ≤ b)) : List ℕ) = [4, 5, 6, 8, 12] := by
  native_decide
