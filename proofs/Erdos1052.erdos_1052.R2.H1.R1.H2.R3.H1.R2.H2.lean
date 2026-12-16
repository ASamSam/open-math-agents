import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R2.H2

For `p ≡ 2 (mod 3)` and odd `e`, `p ^ e ≡ 2`, so `3 ∣ 1 + p ^ e`. Hence `3 ^ c` divides the product over
the filtered primes (`c` its card), hence the whole product, which is nonzero; so `c ≤ v₃`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2
-- Credit: @dogaozden (proof adapted from the identical merged step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H2)

open Finset in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H2.lean (proof of this lemma)
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2.H2 := by
  intro P e
  refine (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).1 ?_
  rw [← prod_const]
  refine (prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ P))
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
  simpa [add_comm] using (by omega : 3 ∣ p + 1).trans (h2.nat_add_dvd_pow_add_pow p 1)
