import Mathlib.Tactic

set_option maxHeartbeats 2000000

private def propP6 (a : Fin 6 → Fin 6 → Int) : Prop :=
  ∀ i p : Fin 6, ∀ j q : Fin 6,
    i ≠ p → j ≠ q →
    Int.natAbs (Int.natAbs ((i : Int) - (p : Int)) - Int.natAbs ((j : Int) - (q : Int))) = 2 →
    a i j + a i q + a p j + a p q = 0

private lemma q21_sign_sq {x : ℤ} (h : x = 1 ∨ x = -1) : x ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

private lemma q21_sign_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma q21_eq_of_mul_eq_one {x y : ℤ}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (h : x * y = 1) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at *

private lemma q21_prod_four_eq_one {w x y z : ℤ}
    (hw : w = 1 ∨ w = -1) (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1)
    (hs : w + x + y + z = 0) : w * x * y * z = 1 := by
  rcases hw with rfl | rfl <;> rcases hx with rfl | rfl <;>
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num at *

private def cval (a : Fin 6 → Fin 6 → ℤ) (i : Fin 6) (j : Fin 5) : ℤ :=
  a i (j.castLE (by omega)) * a i j.succ

private lemma cval_sign (a : Fin 6 → Fin 6 → ℤ) (hsign : ∀ i j, a i j = 1 ∨ a i j = -1)
    (i : Fin 6) (j : Fin 5) : cval a i j = 1 ∨ cval a i j = -1 := by
  unfold cval
  exact q21_sign_mul (hsign i (j.castLE (by omega))) (hsign i j.succ)

private lemma cprod (a : Fin 6 → Fin 6 → ℤ) (hsign : ∀ i j, a i j = 1 ∨ a i j = -1)
    (i : Fin 6) (j : Fin 4) :
    cval a i (j.castLE (by omega)) * cval a i j.succ =
      a i (j.castLE (by omega)) * a i j.succ.succ := by
  have h0 : (j.castLE (by omega : 4 ≤ 5)).castLE (by omega : 5 ≤ 6) =
      j.castLE (by omega : 4 ≤ 6) := by ext; simp
  have h2 : j.succ.castLE (by omega : 5 ≤ 6) =
      (j.castLE (by omega : 4 ≤ 5)).succ := by ext; simp
  have hs := q21_sign_sq (hsign i (j.castLE (by omega : 4 ≤ 5)).succ)
  unfold cval
  rw [h0, h2]
  calc
    (a i (j.castLE (by omega : 4 ≤ 6)) * a i (j.castLE (by omega : 4 ≤ 5)).succ) *
        (a i (j.castLE (by omega : 4 ≤ 5)).succ * a i j.succ.succ)
        = (a i (j.castLE (by omega : 4 ≤ 6)) * a i j.succ.succ) *
            (a i (j.castLE (by omega : 4 ≤ 5)).succ) ^ 2 := by ring
    _ = a i (j.castLE (by omega : 4 ≤ 6)) * a i j.succ.succ := by
      rw [hs]
      ring

private lemma htel (a : Fin 6 → Fin 6 → ℤ) (hsign : ∀ i j, a i j = 1 ∨ a i j = -1)
    (i : Fin 6) (j : Fin 5) : a i j.succ = a i (j.castLE (by omega : 5 ≤ 6)) * cval a i j := by
  have hs := q21_sign_sq (hsign i (j.castLE (by omega : 5 ≤ 6)))
  unfold cval
  symm
  calc
    a i (j.castLE (by omega : 5 ≤ 6)) * (a i (j.castLE (by omega : 5 ≤ 6)) * a i j.succ)
        = (a i (j.castLE (by omega : 5 ≤ 6))) ^ 2 * a i j.succ := by ring
    _ = a i j.succ := by rw [hs]; ring

private lemma hrow3 (a : Fin 6 → Fin 6 → ℤ) (hsign : ∀ i j, a i j = 1 ∨ a i j = -1)
    (i : Fin 6) : a i 0 * a i 3 = cval a i 0 * cval a i 1 * cval a i 2 := by
  have h1 := q21_sign_sq (hsign i 1)
  have h2 := q21_sign_sq (hsign i 2)
  norm_num [cval]
  ring_nf at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem q21_part3 (a : Fin 6 → Fin 6 → ℤ)
    (hsign : ∀ i j, a i j = 1 ∨ a i j = -1)
    (ha11 : a 0 0 = 1)
    (hP : propP6 a) :
    ∀ i j : Fin 6, a i j = a i 0 * a 0 j := by
  have rect_prod : ∀ (r s : Fin 6) (j q : Fin 6), r ≠ s → j ≠ q →
      Int.natAbs (Int.natAbs ((r : Int) - (s : Int)) - Int.natAbs ((j : Int) - (q : Int))) = 2 →
      a r j * a r q * a s j * a s q = 1 := by
    intro r s j q hrs hjq hd
    exact q21_prod_four_eq_one (hsign r j) (hsign r q) (hsign s j) (hsign s q)
      (hP r s j q hrs hjq hd)
  have hc_shift3 : ∀ (i : Fin 3) (j : Fin 5),
      cval a (Fin.natAdd 3 i) j = cval a ⟨i.val, by omega⟩ j := by
    intro i j
    let i0 : Fin 6 := ⟨i.val, by omega⟩
    let i3 : Fin 6 := Fin.natAdd 3 i
    let j0 : Fin 6 := j.castLE (by omega : 5 ≤ 6)
    let j1 : Fin 6 := j.succ
    have hrs : i0 ≠ i3 := by
      apply Fin.ne_of_val_ne
      simp [i0, i3]
    have hjq : j0 ≠ j1 := by
      apply Fin.ne_of_val_ne
      simp [j0, j1]
    have hd : Int.natAbs (Int.natAbs ((i0 : Int) - (i3 : Int)) -
        Int.natAbs ((j0 : Int) - (j1 : Int))) = 2 := by
      norm_num [i0, i3, j0, j1, Fin.natAdd, Fin.succ]
    have hp := rect_prod i0 i3 j0 j1 hrs hjq hd
    apply q21_eq_of_mul_eq_one (cval_sign a hsign i3 j) (cval_sign a hsign i0 j)
    unfold cval
    dsimp [i0, i3, j0, j1] at hp ⊢
    ring_nf at hp ⊢
    exact hp
  have hdrel_raw : ∀ (r s : Fin 6) (j : Fin 4), r ≠ s →
      Int.natAbs (Int.natAbs ((r : Int) - (s : Int)) -
        Int.natAbs (((j.castLE (by omega : 4 ≤ 6) : Fin 6) : Int) -
          ((j.succ.succ : Fin 6) : Int))) = 2 →
      (cval a r (j.castLE (by omega : 4 ≤ 5)) * cval a r j.succ) *
      (cval a s (j.castLE (by omega : 4 ≤ 5)) * cval a s j.succ) = 1 := by
    intro r s j hrs hd
    rw [cprod a hsign r j, cprod a hsign s j]
    have hjq : (j.castLE (by omega : 4 ≤ 6) : Fin 6) ≠ j.succ.succ := by
      apply Fin.ne_of_val_ne
      simp
      omega
    have hp := rect_prod r s (j.castLE (by omega : 4 ≤ 6)) j.succ.succ hrs hjq hd
    ring_nf at hp ⊢
    exact hp
  have hd01 : ∀ j : Fin 4,
      (cval a 0 (j.castLE (by omega : 4 ≤ 5)) * cval a 0 j.succ) *
      (cval a 1 (j.castLE (by omega : 4 ≤ 5)) * cval a 1 j.succ) = 1 := by
    intro j
    have hd : Int.natAbs (Int.natAbs (((0 : Fin 6) : Int) - ((4 : Fin 6) : Int)) -
        Int.natAbs (((j.castLE (by omega : 4 ≤ 6) : Fin 6) : Int) -
          ((j.succ.succ : Fin 6) : Int))) = 2 := by
      have hji : ((j.castLE (by omega : 4 ≤ 6) : Fin 6) : Int) -
          ((j.succ.succ : Fin 6) : Int) = -2 := by
        simp [Fin.succ]
        ring
      rw [hji]
      norm_num
    have hp := hdrel_raw 0 4 j (by decide) hd
    have h41 := hc_shift3 (1 : Fin 3) (j.castLE (by omega : 4 ≤ 5))
    change cval a 4 (j.castLE (by omega : 4 ≤ 5)) = cval a 1 (j.castLE (by omega : 4 ≤ 5)) at h41
    have h41s := hc_shift3 (1 : Fin 3) j.succ
    change cval a 4 j.succ = cval a 1 j.succ at h41s
    rw [h41, h41s] at hp
    exact hp
  have hd01_eq : ∀ j : Fin 4,
      cval a 0 (j.castLE (by omega : 4 ≤ 5)) * cval a 1 (j.castLE (by omega : 4 ≤ 5)) =
        cval a 0 j.succ * cval a 1 j.succ := by
    intro j
    have hp := hd01 j
    apply q21_eq_of_mul_eq_one
    · exact q21_sign_mul (cval_sign a hsign 0 _) (cval_sign a hsign 1 _)
    · exact q21_sign_mul (cval_sign a hsign 0 _) (cval_sign a hsign 1 _)
    · ring_nf at hp ⊢
      exact hp
  have hprod01 : (cval a 0 0 * cval a 0 1 * cval a 0 2) *
      (cval a 1 0 * cval a 1 1 * cval a 1 2) = 1 := by
    have hp := rect_prod 0 1 0 3 (by decide) (by decide) (by norm_num)
    rw [← hrow3 a hsign 0, ← hrow3 a hsign 1]
    ring_nf at hp ⊢
    exact hp
  have hd0prod : (cval a 0 0 * cval a 1 0) * (cval a 0 1 * cval a 1 1) *
      (cval a 0 2 * cval a 1 2) = 1 := by
    rw [← hprod01]
    ring
  have hd0val : cval a 0 0 * cval a 1 0 = 1 := by
    have h01 := hd01_eq 0
    have h12 := hd01_eq 1
    change cval a 0 0 * cval a 1 0 = cval a 0 1 * cval a 1 1 at h01
    change cval a 0 1 * cval a 1 1 = cval a 0 2 * cval a 1 2 at h12
    rw [← h12, ← h01] at hd0prod
    rcases q21_sign_mul (cval_sign a hsign 0 0) (cval_sign a hsign 1 0) with hd | hd
    · exact hd
    · norm_num [hd] at hd0prod
  have hc01_0 : cval a 0 0 = cval a 1 0 :=
    q21_eq_of_mul_eq_one (cval_sign a hsign 0 0) (cval_sign a hsign 1 0) hd0val
  have hdchain : ∀ j : Fin 5, cval a 0 j * cval a 1 j = 1 := by
    intro j
    fin_cases j
    · exact hd0val
    · change cval a 0 1 * cval a 1 1 = 1
      have h := hd01_eq 0
      change cval a 0 0 * cval a 1 0 = cval a 0 1 * cval a 1 1 at h
      rw [← h]
      exact hd0val
    · change cval a 0 2 * cval a 1 2 = 1
      have h0 := hd01_eq 0
      have h1 := hd01_eq 1
      change cval a 0 0 * cval a 1 0 = cval a 0 1 * cval a 1 1 at h0
      change cval a 0 1 * cval a 1 1 = cval a 0 2 * cval a 1 2 at h1
      rw [← h1, ← h0]
      exact hd0val
    · change cval a 0 3 * cval a 1 3 = 1
      have h0 := hd01_eq 0
      have h1 := hd01_eq 1
      have h2 := hd01_eq 2
      change cval a 0 0 * cval a 1 0 = cval a 0 1 * cval a 1 1 at h0
      change cval a 0 1 * cval a 1 1 = cval a 0 2 * cval a 1 2 at h1
      change cval a 0 2 * cval a 1 2 = cval a 0 3 * cval a 1 3 at h2
      rw [← h2, ← h1, ← h0]
      exact hd0val
    · change cval a 0 4 * cval a 1 4 = 1
      have h0 := hd01_eq 0
      have h1 := hd01_eq 1
      have h2 := hd01_eq 2
      have h3 := hd01_eq 3
      change cval a 0 0 * cval a 1 0 = cval a 0 1 * cval a 1 1 at h0
      change cval a 0 1 * cval a 1 1 = cval a 0 2 * cval a 1 2 at h1
      change cval a 0 2 * cval a 1 2 = cval a 0 3 * cval a 1 3 at h2
      change cval a 0 3 * cval a 1 3 = cval a 0 4 * cval a 1 4 at h3
      rw [← h3, ← h2, ← h1, ← h0]
      exact hd0val
  have hc01 : ∀ j : Fin 5, cval a 0 j = cval a 1 j := by
    intro j
    exact q21_eq_of_mul_eq_one (cval_sign a hsign 0 j) (cval_sign a hsign 1 j) (hdchain j)
  have hd12 : ∀ j : Fin 4,
      (cval a 1 (j.castLE (by omega : 4 ≤ 5)) * cval a 1 j.succ) *
      (cval a 2 (j.castLE (by omega : 4 ≤ 5)) * cval a 2 j.succ) = 1 := by
    intro j
    have hd : Int.natAbs (Int.natAbs (((1 : Fin 6) : Int) - ((5 : Fin 6) : Int)) -
        Int.natAbs (((j.castLE (by omega : 4 ≤ 6) : Fin 6) : Int) -
          ((j.succ.succ : Fin 6) : Int))) = 2 := by
      have hji : ((j.castLE (by omega : 4 ≤ 6) : Fin 6) : Int) -
          ((j.succ.succ : Fin 6) : Int) = -2 := by
        simp [Fin.succ]
        ring
      rw [hji]
      norm_num
    have hp := hdrel_raw 1 5 j (by decide) hd
    have h52 := hc_shift3 (2 : Fin 3) (j.castLE (by omega : 4 ≤ 5))
    change cval a 5 (j.castLE (by omega : 4 ≤ 5)) = cval a 2 (j.castLE (by omega : 4 ≤ 5)) at h52
    have h52s := hc_shift3 (2 : Fin 3) j.succ
    change cval a 5 j.succ = cval a 2 j.succ at h52s
    rw [h52, h52s] at hp
    exact hp
  have hd12_eq : ∀ j : Fin 4,
      cval a 1 (j.castLE (by omega : 4 ≤ 5)) * cval a 2 (j.castLE (by omega : 4 ≤ 5)) =
        cval a 1 j.succ * cval a 2 j.succ := by
    intro j
    have hp := hd12 j
    apply q21_eq_of_mul_eq_one
    · exact q21_sign_mul (cval_sign a hsign 1 _) (cval_sign a hsign 2 _)
    · exact q21_sign_mul (cval_sign a hsign 1 _) (cval_sign a hsign 2 _)
    · ring_nf at hp ⊢
      exact hp
  have hprod12 : (cval a 1 0 * cval a 1 1 * cval a 1 2) *
      (cval a 2 0 * cval a 2 1 * cval a 2 2) = 1 := by
    have hp := rect_prod 1 2 0 3 (by decide) (by decide) (by norm_num)
    rw [← hrow3 a hsign 1, ← hrow3 a hsign 2]
    ring_nf at hp ⊢
    exact hp
  have hd12prod : (cval a 1 0 * cval a 2 0) * (cval a 1 1 * cval a 2 1) *
      (cval a 1 2 * cval a 2 2) = 1 := by
    rw [← hprod12]
    ring
  have hd12val : cval a 1 0 * cval a 2 0 = 1 := by
    have h01 := hd12_eq 0
    have h12 := hd12_eq 1
    change cval a 1 0 * cval a 2 0 = cval a 1 1 * cval a 2 1 at h01
    change cval a 1 1 * cval a 2 1 = cval a 1 2 * cval a 2 2 at h12
    rw [← h12, ← h01] at hd12prod
    rcases q21_sign_mul (cval_sign a hsign 1 0) (cval_sign a hsign 2 0) with hd | hd
    · exact hd
    · norm_num [hd] at hd12prod
  have hdchain12 : ∀ j : Fin 5, cval a 1 j * cval a 2 j = 1 := by
    intro j
    fin_cases j
    · exact hd12val
    · change cval a 1 1 * cval a 2 1 = 1
      have h := hd12_eq 0
      change cval a 1 0 * cval a 2 0 = cval a 1 1 * cval a 2 1 at h
      rw [← h]
      exact hd12val
    · change cval a 1 2 * cval a 2 2 = 1
      have h0 := hd12_eq 0
      have h1 := hd12_eq 1
      change cval a 1 0 * cval a 2 0 = cval a 1 1 * cval a 2 1 at h0
      change cval a 1 1 * cval a 2 1 = cval a 1 2 * cval a 2 2 at h1
      rw [← h1, ← h0]
      exact hd12val
    · change cval a 1 3 * cval a 2 3 = 1
      have h0 := hd12_eq 0
      have h1 := hd12_eq 1
      have h2 := hd12_eq 2
      change cval a 1 0 * cval a 2 0 = cval a 1 1 * cval a 2 1 at h0
      change cval a 1 1 * cval a 2 1 = cval a 1 2 * cval a 2 2 at h1
      change cval a 1 2 * cval a 2 2 = cval a 1 3 * cval a 2 3 at h2
      rw [← h2, ← h1, ← h0]
      exact hd12val
    · change cval a 1 4 * cval a 2 4 = 1
      have h0 := hd12_eq 0
      have h1 := hd12_eq 1
      have h2 := hd12_eq 2
      have h3 := hd12_eq 3
      change cval a 1 0 * cval a 2 0 = cval a 1 1 * cval a 2 1 at h0
      change cval a 1 1 * cval a 2 1 = cval a 1 2 * cval a 2 2 at h1
      change cval a 1 2 * cval a 2 2 = cval a 1 3 * cval a 2 3 at h2
      change cval a 1 3 * cval a 2 3 = cval a 1 4 * cval a 2 4 at h3
      rw [← h3, ← h2, ← h1, ← h0]
      exact hd12val
  have hc12 : ∀ j : Fin 5, cval a 1 j = cval a 2 j := by
    intro j
    exact q21_eq_of_mul_eq_one (cval_sign a hsign 1 j) (cval_sign a hsign 2 j) (hdchain12 j)
  have hc_all : ∀ (i : Fin 6) (j : Fin 5), cval a i j = cval a 0 j := by
    intro i j
    fin_cases i
    · rfl
    · exact (hc01 j).symm
    · exact (hc12 j).symm.trans (hc01 j).symm
    · have h := hc_shift3 (0 : Fin 3) j
      change cval a 3 j = cval a 0 j at h
      exact h
    · have h := hc_shift3 (1 : Fin 3) j
      change cval a 4 j = cval a 1 j at h
      exact h.trans (hc01 j).symm
    · have h := hc_shift3 (2 : Fin 3) j
      change cval a 5 j = cval a 2 j at h
      exact h.trans ((hc12 j).symm.trans (hc01 j).symm)
  intro i j
  fin_cases j
  · change a i 0 = a i 0 * a 0 0
    rw [ha11]
    ring
  · change a i 1 = a i 0 * a 0 1
    have hi0 : a i 1 = a i 0 * cval a i 0 := by
      simpa using htel a hsign i (0 : Fin 5)
    have h00 : a 0 1 = a 0 0 * cval a 0 0 := by
      simpa using htel a hsign 0 (0 : Fin 5)
    rw [hi0, h00, ha11, hc_all i 0]
    ring
  · change a i 2 = a i 0 * a 0 2
    have hi0 : a i 1 = a i 0 * cval a i 0 := by
      simpa using htel a hsign i (0 : Fin 5)
    have h00 : a 0 1 = a 0 0 * cval a 0 0 := by
      simpa using htel a hsign 0 (0 : Fin 5)
    have hi1 : a i 2 = a i 1 * cval a i 1 := by
      simpa using htel a hsign i (1 : Fin 5)
    have h01 : a 0 2 = a 0 1 * cval a 0 1 := by
      simpa using htel a hsign 0 (1 : Fin 5)
    rw [hi1, hi0, h01, h00, ha11, hc_all i 0, hc_all i 1]
    ring
  · change a i 3 = a i 0 * a 0 3
    have hi0 : a i 1 = a i 0 * cval a i 0 := by
      simpa using htel a hsign i (0 : Fin 5)
    have h00 : a 0 1 = a 0 0 * cval a 0 0 := by
      simpa using htel a hsign 0 (0 : Fin 5)
    have hi1 : a i 2 = a i 1 * cval a i 1 := by
      simpa using htel a hsign i (1 : Fin 5)
    have h01 : a 0 2 = a 0 1 * cval a 0 1 := by
      simpa using htel a hsign 0 (1 : Fin 5)
    have hi2 : a i 3 = a i 2 * cval a i 2 := by
      simpa using htel a hsign i (2 : Fin 5)
    have h02 : a 0 3 = a 0 2 * cval a 0 2 := by
      simpa using htel a hsign 0 (2 : Fin 5)
    rw [hi2, hi1, hi0, h02, h01, h00, ha11, hc_all i 0, hc_all i 1, hc_all i 2]
    ring
  · change a i 4 = a i 0 * a 0 4
    have hi0 : a i 1 = a i 0 * cval a i 0 := by
      simpa using htel a hsign i (0 : Fin 5)
    have h00 : a 0 1 = a 0 0 * cval a 0 0 := by
      simpa using htel a hsign 0 (0 : Fin 5)
    have hi1 : a i 2 = a i 1 * cval a i 1 := by
      simpa using htel a hsign i (1 : Fin 5)
    have h01 : a 0 2 = a 0 1 * cval a 0 1 := by
      simpa using htel a hsign 0 (1 : Fin 5)
    have hi2 : a i 3 = a i 2 * cval a i 2 := by
      simpa using htel a hsign i (2 : Fin 5)
    have h02 : a 0 3 = a 0 2 * cval a 0 2 := by
      simpa using htel a hsign 0 (2 : Fin 5)
    have hi3 : a i 4 = a i 3 * cval a i 3 := by
      simpa using htel a hsign i (3 : Fin 5)
    have h03 : a 0 4 = a 0 3 * cval a 0 3 := by
      simpa using htel a hsign 0 (3 : Fin 5)
    rw [hi3, hi2, hi1, hi0, h03, h02, h01, h00, ha11, hc_all i 0, hc_all i 1, hc_all i 2, hc_all i 3]
    ring
  · change a i 5 = a i 0 * a 0 5
    have hi0 : a i 1 = a i 0 * cval a i 0 := by
      simpa using htel a hsign i (0 : Fin 5)
    have h00 : a 0 1 = a 0 0 * cval a 0 0 := by
      simpa using htel a hsign 0 (0 : Fin 5)
    have hi1 : a i 2 = a i 1 * cval a i 1 := by
      simpa using htel a hsign i (1 : Fin 5)
    have h01 : a 0 2 = a 0 1 * cval a 0 1 := by
      simpa using htel a hsign 0 (1 : Fin 5)
    have hi2 : a i 3 = a i 2 * cval a i 2 := by
      simpa using htel a hsign i (2 : Fin 5)
    have h02 : a 0 3 = a 0 2 * cval a 0 2 := by
      simpa using htel a hsign 0 (2 : Fin 5)
    have hi3 : a i 4 = a i 3 * cval a i 3 := by
      simpa using htel a hsign i (3 : Fin 5)
    have h03 : a 0 4 = a 0 3 * cval a 0 3 := by
      simpa using htel a hsign 0 (3 : Fin 5)
    have hi4 : a i 5 = a i 4 * cval a i 4 := by
      simpa using htel a hsign i (4 : Fin 5)
    have h04 : a 0 5 = a 0 4 * cval a 0 4 := by
      simpa using htel a hsign 0 (4 : Fin 5)
    rw [hi4, hi3, hi2, hi1, hi0, h04, h03, h02, h01, h00, ha11, hc_all i 0, hc_all i 1, hc_all i 2, hc_all i 3, hc_all i 4]
    ring
