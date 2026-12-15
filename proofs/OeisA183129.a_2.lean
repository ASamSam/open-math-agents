import FormalConjectures.OEIS.«183129»

open PowerSeries OeisA183129 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/proofs/OeisA181076.a_2.lean (the same proof script works for this lemma, whose statement has the same shape)
theorem OMA.solution : type_of% @OeisA183129.a_2 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {1,2})] <;>
    (try rintro (_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog]
  rfl'

