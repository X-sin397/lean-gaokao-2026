import Mathlib.Tactic
open scoped BigOperators

/-
  2026 天津卷 第19题
  等差数列 {a_n}、等比数列 {b_n}：a₁=2, b₁=1, a₂=b₁+b₂, a₄=b₃-b₁。
  (1) 解得公差 d=2、公比 q=3，故 a_n=2n，b_n=3^(n-1)。
  (2) E_n={x≤n | x=a_k 或 x=b_k}，c_n=|E_n| = ⌊n/2⌋ + (⌊log₃ n⌋+1)。
      (i) c_{3^n} = (3^n-1)/2 + n + 1。
      (ii) Σ_{m=1}^{3^n-1}(-1)^m a_m c_m = 3M² + n·3^n，M=(3^n-1)/2。
           一般 n 的完整恒等式在命名空间 TJ19 中端到端证明（TJ19.q19_2ii）。
-/

-- (1) 求公差与公比
example (d q : ℤ) (hq : q ≠ 0)
    (h2 : (2:ℤ) + d = 1 + q) (h4 : (2:ℤ) + 3*d = q^2 - 1) : d = 2 ∧ q = 3 := by
  have hqeq : q^2 - 3*q = 0 := by nlinarith [h2, h4]
  have hfac : q*(q-3) = 0 := by nlinarith [hqeq]
  have hq3 : q = 3 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exfalso; exact hq h
    · nlinarith
  constructor
  · nlinarith [h2, hq3]
  · exact hq3

-- (2)(i) Nat.log 闭式
example (n : ℕ) : Nat.log 3 (3^n) + 1 = n + 1 := by
  rw [Nat.log_pow (by norm_num : 1 < 3) n]

-- (2)(i) 计数：偶数项与 3 的幂项个数
example (n : ℕ) :
    ((Finset.Icc 1 ((3^n - 1)/2)).image (fun k : ℕ => (2*k : ℤ))).card
      = (3^n - 1)/2 := by
  have hinj : Function.Injective (fun k : ℕ => (2*k : ℤ)) := by
    intro a b hab
    have habz : (a : ℤ) = (b : ℤ) := by nlinarith
    exact_mod_cast habz
  rw [Finset.card_image_of_injective _ hinj]
  simp

example (n : ℕ) :
    ((Finset.range (n+1)).image (fun k : ℕ => (3:ℤ)^k)).card = n+1 := by
  have hinj : Function.Injective (fun k : ℕ => (3:ℤ)^k) := by
    intro a b hab
    exact pow_right_injective₀ (by norm_num : (0:ℤ) < 3) (by norm_num : (3:ℤ) ≠ 1) hab
  rw [Finset.card_image_of_injective _ hinj]
  simp

namespace TJ19

lemma log_block (n m : ℕ) (hm1 : 3^n ≤ m) (hm2 : m < 3^(n+1)) : Nat.log 3 m = n := by
  rw [Nat.log_eq_iff]
  · exact ⟨hm1, hm2⟩
  · right
    constructor
    · norm_num
    · have hmpos : 0 < m := by
        have h3n : 0 < 3^n := by positivity
        omega
      exact ne_of_gt hmpos

lemma sum_range_two_mul (K : ℕ) (g : ℕ → ℤ) :
    (∑ m ∈ Finset.range (2*K), g m) = ∑ j ∈ Finset.range K, (g (2*j) + g (2*j+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [show 2*(K+1) = (2*K+1)+1 by ring]
      rw [Finset.sum_range_succ]
      rw [show 2*K+1 = (2*K)+1 by omega]
      rw [Finset.sum_range_succ]
      rw [Finset.sum_range_succ]
      rw [ih]
      ring

def cval (m : ℕ) : ℤ := ((m / 2 : ℕ) : ℤ) + ((Nat.log 3 m + 1 : ℕ) : ℤ)

def f (m : ℕ) : ℤ := (-1 : ℤ)^m * (2 * (m : ℤ)) * cval m

def Ssum (n : ℕ) : ℤ := ∑ m ∈ Finset.range (3^n), f m

lemma odd_pow3 (n : ℕ) : Odd (3^n) := (by norm_num : Odd (3:ℕ)).pow

lemma odd_succ_div_two (a : ℕ) (ha : Odd a) : (a+1)/2 = a/2 + 1 := by
  rcases ha with ⟨k, hk⟩
  rw [hk]
  omega

lemma pow3_decomp (n : ℕ) : (3^n : ℤ) = 2 * (((3^n)/2 : ℕ) : ℤ) + 1 := by
  have hmod : 3^n % 2 = 1 := Nat.odd_iff.mp (odd_pow3 n)
  have hdm := Nat.div_add_mod (3^n) 2
  have hnat : 3^n = 2 * (3^n/2) + 1 := by omega
  exact_mod_cast hnat

lemma pair (n j : ℕ) (hj : j < 3^n) :
    f (3^n + 2*j) + f (3^n + 2*j + 1)
      = 3*(3^n : ℤ) + 6*(j:ℤ) + 2*(n:ℤ) + 3 := by
  let m0 := 3^n + 2*j
  let m1 := m0 + 1
  have hodd0 : Odd m0 := by
    dsimp [m0]
    exact (odd_pow3 n).add_even ⟨j, by ring⟩
  have heven1 : Even m1 := by
    rcases hodd0 with ⟨k, hk⟩
    dsimp [m1]
    use k+1
    omega
  have hsign0 : (-1 : ℤ)^m0 = -1 := hodd0.neg_one_pow
  have hsign1 : (-1 : ℤ)^m1 = 1 := heven1.neg_one_pow
  have hm0ge : 3^n ≤ m0 := by dsimp [m0]; omega
  have hm1ge : 3^n ≤ m1 := by dsimp [m1, m0]; omega
  have hm0lt : m0 < 3^(n+1) := by
    rw [pow_succ]
    dsimp [m0]
    nlinarith [hj]
  have hm1lt : m1 < 3^(n+1) := by
    rw [pow_succ]
    dsimp [m1, m0]
    nlinarith [hj]
  have hlog0 : Nat.log 3 m0 = n := log_block n m0 hm0ge hm0lt
  have hlog1 : Nat.log 3 m1 = n := log_block n m1 hm1ge hm1lt
  have hdiv0 : m0 / 2 = (3^n)/2 + j := by
    dsimp [m0]
    rw [Nat.add_mul_div_left]
    norm_num
  have hdiv1 : m1 / 2 = (3^n)/2 + j + 1 := by
    dsimp [m1]
    rw [odd_succ_div_two m0 hodd0, hdiv0]
  have hm0z : (m0 : ℤ) = (3^n : ℤ) + 2*(j:ℤ) := by simp [m0]
  have hm1z : (m1 : ℤ) = (3^n : ℤ) + 2*(j:ℤ) + 1 := by simp [m1, hm0z]
  dsimp [f, cval]
  change (-1 : ℤ)^m0 * (2*(m0:ℤ)) * (((m0/2:ℕ):ℤ) + ((Nat.log 3 m0 + 1:ℕ):ℤ))
       + (-1 : ℤ)^m1 * (2*(m1:ℤ)) * (((m1/2:ℕ):ℤ) + ((Nat.log 3 m1 + 1:ℕ):ℤ))
       = 3*(3^n : ℤ) + 6*(j:ℤ) + 2*(n:ℤ) + 3
  rw [hsign0, hsign1, hlog0, hlog1, hdiv0, hdiv1, hm0z, hm1z]
  simp only [Nat.cast_add]
  rw [pow3_decomp n]
  ring

lemma M_succ (n : ℕ) : (3^(n+1) - 1)/2 = 3*((3^n - 1)/2) + 1 := by
  have hmod : 3^n % 2 = 1 := Nat.odd_iff.mp (odd_pow3 n)
  have hdm := Nat.div_add_mod (3^n) 2
  rw [pow_succ]
  omega

lemma M_decomp (n : ℕ) : (3^n : ℤ) = 2 * ((((3^n - 1)/2 : ℕ) : ℤ)) + 1 := by
  have hmod : 3^n % 2 = 1 := Nat.odd_iff.mp (odd_pow3 n)
  have hdm := Nat.div_add_mod (3^n) 2
  have hnat : 3^n = 2 * ((3^n - 1)/2) + 1 := by omega
  exact_mod_cast hnat

lemma sumj_double (K : ℕ) (hK : 1 ≤ K) :
    (∑ j ∈ Finset.range K, (j : ℤ)) * 2 = (K:ℤ) * ((K:ℤ) - 1) := by
  have h := Finset.sum_range_id_mul_two K
  have hz := congrArg (fun t : ℕ => (t : ℤ)) h
  norm_num [Nat.cast_mul, Nat.cast_sub hK] at hz
  simpa using hz

lemma incr_double (n : ℕ) :
    2 * (∑ m ∈ Finset.range (2 * 3^n), f (3^n + m))
      = 4 * (3^n : ℤ) * (3 * (3^n : ℤ) + (n : ℤ)) := by
  rw [sum_range_two_mul]
  rw [Finset.mul_sum]
  have hpair : (∑ j ∈ Finset.range (3^n), 2 * (f (3^n + 2*j) + f (3^n + (2*j+1))))
      = ∑ j ∈ Finset.range (3^n), 2 * (3*(3^n : ℤ) + 6*(j:ℤ) + 2*(n:ℤ) + 3) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : 3^n + (2*j+1) = 3^n + 2*j + 1 := by omega
    rw [hji, pair n j (Finset.mem_range.mp hj)]
  rw [hpair]
  have hexpand :
      (∑ j ∈ Finset.range (3^n), 2 * (3*(3^n : ℤ) + 6*(j:ℤ) + 2*(n:ℤ) + 3))
        = (3^n : ℤ) * (6*(3^n : ℤ) + 4*(n:ℤ) + 6)
          + 12 * (∑ j ∈ Finset.range (3^n), (j:ℤ)) := by
    calc
      (∑ j ∈ Finset.range (3^n), 2 * (3*(3^n : ℤ) + 6*(j:ℤ) + 2*(n:ℤ) + 3))
          = ∑ j ∈ Finset.range (3^n), ((6*(3^n : ℤ) + 4*(n:ℤ) + 6) + 12*(j:ℤ)) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ = (∑ j ∈ Finset.range (3^n), (6*(3^n : ℤ) + 4*(n:ℤ) + 6))
          + (∑ j ∈ Finset.range (3^n), 12*(j:ℤ)) := by rw [Finset.sum_add_distrib]
      _ = (3^n : ℤ) * (6*(3^n : ℤ) + 4*(n:ℤ) + 6)
          + 12 * (∑ j ∈ Finset.range (3^n), (j:ℤ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
              simp [Nat.cast_pow]
  rw [hexpand]
  have hKpos : 1 ≤ 3^n := by
    have hp : 0 < 3^n := by positivity
    omega
  have hj := sumj_double (3^n) hKpos
  norm_num [Nat.cast_pow] at hj
  nlinarith

lemma diff_nat (n : ℕ) :
    2 * (3 * ((3^(n+1) - 1)/2)^2 + (n+1) * 3^(n+1))
      = 2 * (3 * ((3^n - 1)/2)^2 + n * 3^n) + 4 * 3^n * (3 * 3^n + n) := by
  rw [M_succ n]
  rw [show 3^(n+1) = 3 * 3^n by rw [pow_succ]; ring]
  have hmod : 3^n % 2 = 1 := Nat.odd_iff.mp (odd_pow3 n)
  have hdm := Nat.div_add_mod (3^n) 2
  have hM : 3^n = 2 * ((3^n - 1)/2) + 1 := by omega
  nlinarith

lemma main (n : ℕ) :
    Ssum n = 3 * ((((3^n - 1)/2 : ℕ) : ℤ))^2 + (n:ℤ) * (3:ℤ)^n := by
  induction n with
  | zero => simp [Ssum, f]
  | succ n ih =>
      unfold Ssum
      rw [show 3^(n+1) = 3^n + 2 * 3^n by rw [pow_succ]; ring]
      rw [Finset.sum_range_add]
      rw [← show 3^(n+1) = 3^n + 2 * 3^n by rw [pow_succ]; ring]
      change Ssum n + (∑ x ∈ Finset.range (2 * 3^n), f (3^n + x)) = _
      rw [ih]
      have hinc := incr_double n
      have hz := congrArg (fun t : ℕ => (t : ℤ)) (diff_nat n)
      norm_num [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hz hinc ⊢
      nlinarith

lemma sum_Icc_eq (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 (3^n - 1), f m) = Ssum n := by
  have h3pos : 1 ≤ 3^n := by
    have hp : 0 < 3^n := by positivity
    omega
  have hset : Finset.range (3^n) = insert 0 (Finset.Icc 1 (3^n - 1)) := by
    ext m
    simp
    omega
  unfold Ssum
  rw [hset, Finset.sum_insert]
  · simp [f]
  · simp

theorem q19_2ii (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 ((3^n - 1 : ℕ)), (-1:ℤ)^m * (2*(m:ℤ)) *
        (((m/2 : ℕ):ℤ) + ((Nat.log 3 m + 1 : ℕ):ℤ)))
      = 3 * ((((3^n - 1)/2 : ℕ) : ℤ))^2 + (n:ℤ) * (3:ℤ)^n := by
  change (∑ m ∈ Finset.Icc 1 (3^n - 1), f m) = _
  rw [sum_Icc_eq n]
  exact main n

end TJ19
