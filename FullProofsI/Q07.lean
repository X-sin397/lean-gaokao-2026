import Mathlib.Tactic

/-
  2026 新高考 I 卷 第7题（原卷核对：一百零八塔，分组等差）
  12 行塔数为 1,3,3,5,5,7,9,11,13,15,17,19，总和 108。
  6 组两两之和成公差 d>0 的等差数列；选项中只有 d=4 可行，答案 B。
  思路：设首项 b1，则 6*b1+15*d=108；且各塔数全为奇数，故每组和（含 b1）为偶数。
  d=2 ⟹ b1=13 奇；d=6 ⟹ b1=3 奇；d=8 ⟹ 6*b1+120=108 不可能；d=4 给出显式分组。
-/
private def towers : List ℕ := [1, 3, 3, 5, 5, 7, 9, 11, 13, 15, 17, 19]

private def IsPairing (d : ℕ) (p : List (ℕ × ℕ)) : Prop :=
  ∃ b1 : ℕ,
    p.length = 6 ∧
    List.Perm (p.flatMap (fun q => [q.1, q.2])) towers ∧
    List.Perm (p.map (fun q => q.1 + q.2)) (List.ofFn (fun i : Fin 6 => b1 + (i : ℕ) * d))

private lemma flatMap_sum (p : List (ℕ × ℕ)) :
    (p.flatMap (fun q => [q.1, q.2])).sum = (p.map (fun q => q.1 + q.2)).sum := by
  induction p with
  | nil => simp
  | cons q tl ih => simp [ih, add_assoc]

private lemma pairing_sum (d : ℕ) (p : List (ℕ × ℕ)) (h : IsPairing d p) :
    ∃ b1 : ℕ, 6 * b1 + 15 * d = 108 ∧ b1 % 2 = 0 := by
  rcases h with ⟨b1, hlen, hp1, hp2⟩
  refine ⟨b1, ?_, ?_⟩
  · have hAP : (List.ofFn (fun i : Fin 6 => b1 + (i : ℕ) * d)).sum = 6 * b1 + 15 * d := by
      rw [List.sum_ofFn]
      rw [Fin.sum_univ_six]
      norm_num
      omega
    calc
      6 * b1 + 15 * d = (List.ofFn (fun i : Fin 6 => b1 + (i : ℕ) * d)).sum := hAP.symm
      _ = (p.map (fun q => q.1 + q.2)).sum := hp2.sum_eq.symm
      _ = (p.flatMap (fun q => [q.1, q.2])).sum := (flatMap_sum p).symm
      _ = towers.sum := hp1.sum_eq
      _ = 108 := by native_decide
  · have hodd : ∀ n ∈ towers, n % 2 = 1 := by native_decide
    have hmem_q : ∀ q ∈ p, q.1 ∈ towers ∧ q.2 ∈ towers := by
      intro q hq
      constructor
      · have hm : q.1 ∈ p.flatMap (fun r => [r.1, r.2]) := by
          rw [List.mem_flatMap]
          exact ⟨q, hq, by simp⟩
        exact hp1.mem_iff.mp hm
      · have hm : q.2 ∈ p.flatMap (fun r => [r.1, r.2]) := by
          rw [List.mem_flatMap]
          exact ⟨q, hq, by simp⟩
        exact hp1.mem_iff.mp hm
    have heven : ∀ q ∈ p, (q.1 + q.2) % 2 = 0 := by
      intro q hq
      have hm := hmem_q q hq
      have ho1 := hodd q.1 hm.1
      have ho2 := hodd q.2 hm.2
      omega
    have hb1ofn : b1 ∈ List.ofFn (fun i : Fin 6 => b1 + (i : ℕ) * d) := by
      simp
    have hb1map : b1 ∈ p.map (fun q => q.1 + q.2) := hp2.mem_iff.mpr hb1ofn
    rcases List.mem_map.mp hb1map with ⟨q, hq, hqsum⟩
    rw [← hqsum]
    exact heven q hq

private def pairing4 : List (ℕ × ℕ) := [(1, 7), (3, 9), (5, 11), (3, 17), (5, 19), (13, 15)]

example : IsPairing 4 pairing4 := by
  refine ⟨8, ?_, ?_, ?_⟩
  · native_decide
  · native_decide
  · native_decide

example (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8)
    (hpair : ∃ p : List (ℕ × ℕ), IsPairing d p) : d = 4 := by
  rcases hd with rfl | rfl | rfl | rfl
  · rcases hpair with ⟨p, hp⟩
    rcases pairing_sum 2 p hp with ⟨b1, heq, heven⟩
    omega
  · rfl
  · rcases hpair with ⟨p, hp⟩
    rcases pairing_sum 6 p hp with ⟨b1, heq, heven⟩
    omega
  · rcases hpair with ⟨p, hp⟩
    rcases pairing_sum 8 p hp with ⟨b1, heq, heven⟩
    omega
