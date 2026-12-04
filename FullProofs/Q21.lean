import Mathlib.Tactic

/-
  2026 北京卷 第21题（原卷完整结论）
  (1) A1 不具性质 P，A2 具性质 P；
  (2) 5×4 数阵中 1 的个数最多 12（并给出达到 12 的构造）；
  (3) m=n=6, a11=1, 具性质 P ⟹ aᵢⱼ = aᵢ₁·a₁ⱼ（完整证明见 Q21full3.lean）。
-/
private def propP (m n : Nat) (a : Fin m → Fin n → Int) : Prop :=
  ∀ i p : Fin m, ∀ j q : Fin n,
    i ≠ p → j ≠ q →
    Int.natAbs (Int.natAbs ((i : Int) - (p : Int)) - Int.natAbs ((j : Int) - (q : Int))) = 2 →
    a i j + a i q + a p j + a p q = 0

private def A1 : Fin 2 → Fin 4 → Int := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => 1
  | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => 1
  | _, _ => 0

private def A2 : Fin 3 → Fin 4 → Int := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => -1 | 2, 1 => 1 | 2, 2 => -1 | 2, 3 => 1
  | _, _ => 0

private def A5x4 : Fin 5 → Fin 4 → Int := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 1
  | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 1
  | 3, 0 => -1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => -1
  | 4, 0 => 1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => 1
  | _, _ => 0

example : ¬ propP 2 4 A1 := by
  intro h
  have hbad := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide)
  norm_num [A1] at hbad

example : propP 3 4 A2 := by
  intro i p j q hip hjq hcond
  fin_cases i <;> fin_cases p <;> fin_cases j <;> fin_cases q <;>
    norm_num [A2] at *

example : propP 5 4 A5x4 := by
  intro i p j q hip hjq hcond
  fin_cases i <;> fin_cases p <;> fin_cases j <;> fin_cases q <;>
    norm_num [A5x4] at *

example : (∑ i : Fin 5, ∑ j : Fin 4, if A5x4 i j = 1 then (1 : Nat) else 0) = 12 := by
  norm_num [A5x4, Fin.sum_univ_five, Fin.sum_univ_four]

/- (2) 上界：由性质 P 从第1/4行、第2/5行的矩形约束推出总和 ≤4，
   再结合每项 ±1 得 1 的个数 ≤12。 -/
private lemma row_sum_pair14 (a : Fin 5 → Fin 4 → Int) (hP : propP 5 4 a) :
    (∑ j : Fin 4, a 0 j) + (∑ j : Fin 4, a 3 j) = 0 := by
  have h12 := hP 0 3 0 1 (by decide) (by decide) (by norm_num)
  have h23 := hP 0 3 1 2 (by decide) (by decide) (by norm_num)
  have h34 := hP 0 3 2 3 (by decide) (by decide) (by norm_num)
  norm_num [Fin.sum_univ_four]
  let x1 := a 0 0 + a 3 0
  let x2 := a 0 1 + a 3 1
  let x3 := a 0 2 + a 3 2
  let x4 := a 0 3 + a 3 3
  have hx2 : x2 = -x1 := by dsimp [x1, x2] at *; linarith
  have hx3 : x3 = x1 := by dsimp [x1, x3] at *; linarith
  have hx4 : x4 = -x1 := by dsimp [x1, x4] at *; linarith
  dsimp [x1, x2, x3, x4] at *
  nlinarith

private lemma row_sum_pair25 (a : Fin 5 → Fin 4 → Int) (hP : propP 5 4 a) :
    (∑ j : Fin 4, a 1 j) + (∑ j : Fin 4, a 4 j) = 0 := by
  have h12 := hP 1 4 0 1 (by decide) (by decide) (by norm_num)
  have h23 := hP 1 4 1 2 (by decide) (by decide) (by norm_num)
  have h34 := hP 1 4 2 3 (by decide) (by decide) (by norm_num)
  norm_num [Fin.sum_univ_four]
  let x1 := a 1 0 + a 4 0
  let x2 := a 1 1 + a 4 1
  let x3 := a 1 2 + a 4 2
  let x4 := a 1 3 + a 4 3
  have hx2 : x2 = -x1 := by dsimp [x1, x2] at *; linarith
  have hx3 : x3 = x1 := by dsimp [x1, x3] at *; linarith
  have hx4 : x4 = -x1 := by dsimp [x1, x4] at *; linarith
  dsimp [x1, x2, x3, x4] at *
  nlinarith

private lemma row3_sum_le4 (a : Fin 5 → Fin 4 → Int)
    (hsign : ∀ i j, a i j = 1 ∨ a i j = -1) :
    (∑ j : Fin 4, a 2 j) ≤ 4 := by
  have h1 := hsign 2 0
  have h2 := hsign 2 1
  have h3 := hsign 2 2
  have h4 := hsign 2 3
  rw [show ∑ j : Fin 4, a 2 j = a 2 0 + a 2 1 + a 2 2 + a 2 3 by
    norm_num [Fin.sum_univ_four]]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    rw [h1, h2, h3, h4] <;> norm_num

example (a : Fin 5 → Fin 4 → Int)
    (hsign : ∀ i j, a i j = 1 ∨ a i j = -1)
    (hP : propP 5 4 a) :
    (∑ i : Fin 5, ∑ j : Fin 4, a i j) ≤ 4 := by
  have h14 := row_sum_pair14 a hP
  have h25 := row_sum_pair25 a hP
  have h3 := row3_sum_le4 a hsign
  norm_num [Fin.sum_univ_five]
  linarith

example (a : Fin 5 → Fin 4 → Int)
    (hsign : ∀ i j, a i j = 1 ∨ a i j = -1)
    (hP : propP 5 4 a) :
    (∑ i : Fin 5, ∑ j : Fin 4, if a i j = 1 then (1 : Int) else 0) ≤ 12 := by
  have hsum := show (∑ i : Fin 5, ∑ j : Fin 4, a i j) ≤ 4 from by
    have h14 := row_sum_pair14 a hP
    have h25 := row_sum_pair25 a hP
    have h3 := row3_sum_le4 a hsign
    norm_num [Fin.sum_univ_five]
    linarith
  -- 每项 ±1：a_ij = 2·1_{a=1} − 1，故总和 = 2N − 20
  have hitem : ∀ (i : Fin 5) (k : Fin 4),
      a i k = 2 * (if a i k = 1 then (1 : Int) else 0) - 1 := by
    intro i k
    rcases hsign i k with h | h <;> simp [h]
  have hrel : (∑ i : Fin 5, ∑ j : Fin 4, a i j) =
      2 * (∑ i : Fin 5, ∑ j : Fin 4, if a i j = 1 then (1 : Int) else 0) - 20 := by
    calc
      (∑ i : Fin 5, ∑ j : Fin 4, a i j)
          = ∑ i : Fin 5, ∑ j : Fin 4,
              (2 * (if a i j = 1 then (1 : Int) else 0) - 1) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              exact hitem i j
      _ = (∑ i : Fin 5, ∑ j : Fin 4, 2 * (if a i j = 1 then (1 : Int) else 0)) -
          (∑ i : Fin 5, ∑ j : Fin 4, (1 : Int)) := by
              simp_rw [Finset.sum_sub_distrib]
      _ = 2 * (∑ i : Fin 5, ∑ j : Fin 4, if a i j = 1 then (1 : Int) else 0) - 20 := by
              have hleft : (∑ i : Fin 5, ∑ j : Fin 4,
                  2 * (if a i j = 1 then (1 : Int) else 0)) =
                  2 * (∑ i : Fin 5, ∑ j : Fin 4, if a i j = 1 then (1 : Int) else 0) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.mul_sum]
              have hright : (∑ i : Fin 5, ∑ j : Fin 4, (1 : Int)) = 20 := by
                norm_num [Fin.sum_univ_five, Fin.sum_univ_four]
              rw [hleft, hright]
  rw [hrel] at hsum
  linarith
