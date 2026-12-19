import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 17 题（解答题，15 分）
  原题：在 △ABC 中，已知 cos B = 3/4，cos²(A+C) + sin A · sin C = 1。
  (1) 证明：△ABC 为钝角三角形；
  (2) 若 △ABC 面积为 √7/4，求 △ABC 周长。

  原卷答案：
    (1) 由 A+B+C=π 得 cos(A+C) = -cos B = -3/4；代入条件得 sin A sin C = 7/16；
        再由 cos(A+C) = cos A cos C - sin A sin C = -3/4 得 cos A cos C = -5/16 < 0，
        故 A、C 中必有一个钝角。
    (2) sin B = √7/4；面积 S = (1/2)ac sin B = √7/4 ⟹ ac = 2；
        由正弦定理 a = k sin A, c = k sin C 得 k² sin A sin C = ac = 2 ⟹ k² = 32/7；
        从而 b² = k² sin²B = 2 ⟹ b = √2；
        由余弦定理 b² = a²+c²-2ac cos B 得 a²+c² = 5；
        故 (a+c)² = 9 ⟹ a+c = 3；周长 = a+b+c = 3+√2。

  形式化说明：
    - 把 A,B,C 当作 (0,π) 内的实数角，a,b,c 当作正实数边长。
    - 正弦定理以 a = k sin A, b = k sin B, c = k sin C 形式作为假设。
    - 第 (1) 问结论取更强的 ∃X∈{A,C}, π/2<X∧X<π（直接刻画钝角三角形）。
    - 所有关键数值等式（sinA sinC=7/16, cosA cosC=-5/16, sinB=√7/4,
      ac=2, b=√2, a+c=3）均由内核检查的证明链真算得到。
-/

noncomputable section

-- ============ 第 (1) 问：证明钝角三角形 ============
theorem q17_part1
    (A B C : ℝ)
    (hA_pos : 0 < A) (hA_lt : A < Real.pi)
    (hC_pos : 0 < C) (hC_lt : C < Real.pi)
    (hsum : A + B + C = Real.pi)
    (hcosB : Real.cos B = (3 : ℝ) / 4)
    (hcond : (Real.cos (A + C)) ^ 2 + Real.sin A * Real.sin C = 1) :
    ∃ X, (X = A ∨ X = C) ∧ Real.pi / 2 < X ∧ X < Real.pi := by
  have hAC : A + C = Real.pi - B := by linarith
  have hcosAC : Real.cos (A + C) = -(3 : ℝ) / 4 := by
    rw [hAC, Real.cos_pi_sub, hcosB]
    norm_num
  have hsinAsinC : Real.sin A * Real.sin C = (7 : ℝ) / 16 := by
    rw [hcosAC] at hcond
    nlinarith
  have hcosAC_expand :
      Real.cos (A + C) = Real.cos A * Real.cos C - Real.sin A * Real.sin C := by
    rw [Real.cos_add]
  have hcosAcosC : Real.cos A * Real.cos C = -(5 : ℝ) / 16 := by
    rw [hcosAC_expand] at hcosAC
    nlinarith
  have hprod : Real.cos A * Real.cos C < 0 := by nlinarith
  rcases mul_neg_iff.mp hprod with hcase | hcase
  · -- 0 < cos A ∧ cos C < 0，故 C 为钝角
    have hC_gt : Real.pi / 2 < C := by
      by_contra hnot
      have hC_le : C ≤ Real.pi / 2 := le_of_not_gt hnot
      have hmem : C ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [Real.pi_pos]
      have hnonneg : 0 ≤ Real.cos C := Real.cos_nonneg_of_mem_Icc hmem
      linarith [hcase.2]
    exact ⟨C, Or.inr rfl, hC_gt, hC_lt⟩
  · -- cos A < 0 ∧ 0 < cos C，故 A 为钝角
    have hA_gt : Real.pi / 2 < A := by
      by_contra hnot
      have hA_le : A ≤ Real.pi / 2 := le_of_not_gt hnot
      have hmem : A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [Real.pi_pos]
      have hnonneg : 0 ≤ Real.cos A := Real.cos_nonneg_of_mem_Icc hmem
      linarith [hcase.1]
    exact ⟨A, Or.inl rfl, hA_gt, hA_lt⟩

-- ============ 第 (2) 问：求周长 ============
theorem q17_part2
    (A B C a b c k : ℝ)
    (hB_pos : 0 < B) (hB_lt : B < Real.pi)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hsum : A + B + C = Real.pi)
    (hcosB : Real.cos B = (3 : ℝ) / 4)
    (hcond : (Real.cos (A + C)) ^ 2 + Real.sin A * Real.sin C = 1)
    (ha : a = k * Real.sin A)
    (hb_sin : b = k * Real.sin B)
    (hc : c = k * Real.sin C)
    (harea : (1 / 2 : ℝ) * a * c * Real.sin B = Real.sqrt 7 / 4)
    (hcosine : b ^ 2 = a ^ 2 + c ^ 2 - 2 * a * c * Real.cos B) :
    a + b + c = 3 + Real.sqrt 2 := by
  -- sin B = √7/4
  have hsinB_sq : (Real.sin B) ^ 2 = (7 : ℝ) / 16 := by
    have h := Real.sin_sq_add_cos_sq B
    rw [hcosB] at h
    nlinarith
  have hsinB_pos : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB_pos hB_lt
  have hsinB : Real.sin B = Real.sqrt 7 / 4 := by
    have hsqrt_sq : (Real.sqrt 7 / 4) ^ 2 = (7 : ℝ) / 16 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hprod : (Real.sin B - Real.sqrt 7 / 4) * (Real.sin B + Real.sqrt 7 / 4) = 0 := by
      nlinarith
    have hsum_pos : 0 < Real.sin B + Real.sqrt 7 / 4 := by positivity
    have hdiff : Real.sin B - Real.sqrt 7 / 4 = 0 :=
      (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsum_pos)
    linarith
  -- 面积 ⟹ ac = 2
  have hac : a * c = 2 := by
    rw [hsinB] at harea
    have hsqrt7_ne : Real.sqrt 7 ≠ 0 := by positivity
    nlinarith [sq_pos_of_ne_zero hsqrt7_ne]
  -- 条件 ⟹ sin A sin C = 7/16
  have hAC : A + C = Real.pi - B := by linarith
  have hcosAC : Real.cos (A + C) = -(3 : ℝ) / 4 := by
    rw [hAC, Real.cos_pi_sub, hcosB]
    norm_num
  have hsinAsinC : Real.sin A * Real.sin C = (7 : ℝ) / 16 := by
    rw [hcosAC] at hcond
    nlinarith
  -- 正弦定理 ⟹ k² = 32/7
  have hk_sq : k ^ 2 = (32 : ℝ) / 7 := by
    rw [ha, hc] at hac
    ring_nf at hac
    nlinarith
  -- b² = 2
  have hb_sq : b ^ 2 = 2 := by
    rw [hb_sin]
    nlinarith [hk_sq, hsinB_sq]
  -- b = √2
  have hb : b = Real.sqrt 2 := by
    have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hprod : (b - Real.sqrt 2) * (b + Real.sqrt 2) = 0 := by nlinarith
    have hsum_pos : 0 < b + Real.sqrt 2 := by positivity
    have hdiff : b - Real.sqrt 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsum_pos)
    linarith
  -- 余弦定理 ⟹ a² + c² = 5
  have ha2c2 : a ^ 2 + c ^ 2 = 5 := by
    rw [hcosB] at hcosine
    nlinarith [hb_sq, hac]
  -- (a+c)² = 9 ⟹ a+c = 3
  have hac_sum_sq : (a + c) ^ 2 = 9 := by nlinarith
  have hac_sum_pos : 0 < a + c := by positivity
  have hac_sum : a + c = 3 := by
    have hprod : (a + c - 3) * (a + c + 3) = 0 := by nlinarith
    have hsum_pos : 0 < a + c + 3 := by linarith
    have hdiff : a + c - 3 = 0 :=
      (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsum_pos)
    linarith
  calc
    a + b + c = (a + c) + b := by ring
    _ = 3 + Real.sqrt 2 := by rw [hac_sum, hb]
