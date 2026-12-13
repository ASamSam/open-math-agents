import OMAReductions.R_oeis_a110076_R1

open OMA.S_oeis_a110076

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a337479.lean (proof of this lemma)
lemma OMA.a110076_sigma_prime (r : ℕ) (hr : r.Prime) :
    ArithmeticFunction.sigma 1 r = r + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hr.divisors, Finset.sum_pair hr.one_lt.ne]
  omega

lemma OMA.a110076_sigma_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ArithmeticFunction.sigma 1 (p * q) = (p + 1) * (q + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_primes hp hq).2 hpq), OMA.a110076_sigma_prime p hp,
    OMA.a110076_sigma_prime q hq]

theorem OMA.solution : OMA.R_oeis_a110076_R1.H1 := by
  intro n h3 h5
  have hw4 : ArithmeticFunction.sigma 1 9481 = 10 ^ 4 := by
    rw [show (9481 : ℕ) = 19 * 499 by norm_num,
      OMA.a110076_sigma_pq 19 499 (by norm_num) (by norm_num) (by norm_num)] <;> norm_num
  have hw5 : ArithmeticFunction.sigma 1 99301 = 10 ^ 5 := by
    rw [show (99301 : ℕ) = 199 * 499 by norm_num,
      OMA.a110076_sigma_pq 199 499 (by norm_num) (by norm_num) (by norm_num)] <;> norm_num
  interval_cases n
  · unfold a
    have h := Nat.le_findGreatest (P := fun m => ArithmeticFunction.sigma 1 m = 10 ^ 4)
      (m := 9481) (n := 10 ^ 4) (by norm_num) hw4
    exact Nat.lt_of_lt_of_le (by norm_num) h
  · unfold a
    have h := Nat.le_findGreatest (P := fun m => ArithmeticFunction.sigma 1 m = 10 ^ 5)
      (m := 99301) (n := 10 ^ 5) (by norm_num) hw5
    exact Nat.lt_of_lt_of_le (by norm_num) h
