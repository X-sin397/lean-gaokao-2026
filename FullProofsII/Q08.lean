import Mathlib.Tactic

/-!
  2026 新高考 II 卷 第 8 题
  原题：已知 f(x) 是定义域为 R 的偶函数，f(x)+f(x-2)=0，且当 x ∈ [3/2, 3] 时，
        f(x) = x^2 + a x + b，则？
  A. a=-2,b=-3  B. a=-2,b=3  C. a=-4,b=-3  D. a=-4,b=3
  原卷答案：D
-/
example (f : ℝ → ℝ) (a b : ℝ)
    (heven : ∀ x, f (-x) = f x)
    (hfe : ∀ x, f x + f (x - 2) = 0)
    (hform : ∀ x ∈ Set.Icc ((3 : ℝ) / 2) 3, f x = x ^ 2 + a * x + b) :
    a = -4 ∧ b = 3 := by
  have hneg1 : f (-1) = f 1 := heven 1
  have hf1 : f 1 = 0 := by
    have h := hfe 1
    norm_num at h
    rw [hneg1] at h
    linarith
  have hf3 : f 3 = 0 := by
    have h := hfe 3
    norm_num at h
    linarith
  have h3form : f 3 = 9 + 3 * a + b := by
    rw [hform 3 (by norm_num)]
    ring
  have eq1 : 9 + 3 * a + b = 0 := by linarith
  -- f(3/2) = f(5/2)
  have he_half : f (-(1 : ℝ) / 2) = f ((1 : ℝ) / 2) := by
    norm_num [heven]
  have he_5half : f (-(5 : ℝ) / 2) = f ((5 : ℝ) / 2) := by
    norm_num [heven]
  have h1 := hfe ((3 : ℝ) / 2)
  have h2 := hfe (-(1 : ℝ) / 2)
  have h1' : f ((3 : ℝ) / 2) + f (-(1 : ℝ) / 2) = 0 := by
    norm_num at h1 ⊢
    exact h1
  have h2' : f (-(1 : ℝ) / 2) + f (-(5 : ℝ) / 2) = 0 := by
    norm_num at h2 ⊢
    exact h2
  rw [he_half] at h1'
  rw [he_half, he_5half] at h2'
  have hf32_eq : f ((3 : ℝ) / 2) = f ((5 : ℝ) / 2) := by linarith
  have h32form : f ((3 : ℝ) / 2) = ((3 : ℝ) / 2) ^ 2 + a * ((3 : ℝ) / 2) + b := by
    rw [hform ((3 : ℝ) / 2) (by norm_num)]
  have h52form : f ((5 : ℝ) / 2) = ((5 : ℝ) / 2) ^ 2 + a * ((5 : ℝ) / 2) + b := by
    rw [hform ((5 : ℝ) / 2) (by norm_num)]
  rw [h32form, h52form] at hf32_eq
  constructor
  · nlinarith
  · nlinarith
