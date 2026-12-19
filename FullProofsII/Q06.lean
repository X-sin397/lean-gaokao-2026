import Mathlib.Tactic
import Mathlib.Data.Finset.Card

/-!
  2026 新高考 II 卷 第 6 题
  原题：把甲、乙、丙、丁等 8 位员工分为 A、B 两个技术攻关组，要求每组 4 人，
        其中甲、乙同组，丙、丁不同组，则分组方案共有？
  A. 10  B. 12  C. 16  D. 24
  原卷答案：C
  用有限枚举严格计数：以 group A 的成员集合（card=4）表示一种分组（group B 为补集）。
  甲=0,乙=1,丙=2,丁=3，其余为 4..7。条件：甲乙同组；丙丁异组。
-/

abbrev Emp := Fin 8

def validGroup (S : Finset Emp) : Prop :=
  S.card = 4 ∧
  ((0 ∈ S ∧ 1 ∈ S) ∨ (0 ∉ S ∧ 1 ∉ S)) ∧
  ((2 ∈ S ∧ 3 ∉ S) ∨ (2 ∉ S ∧ 3 ∈ S))

def ValidGroup := {S : Finset Emp // validGroup S}

instance : DecidablePred validGroup := fun S => by
  unfold validGroup
  infer_instance

instance : Fintype ValidGroup := by
  unfold ValidGroup
  infer_instance

example : Fintype.card ValidGroup = 16 := by
  native_decide
