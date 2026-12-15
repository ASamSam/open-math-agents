import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5

/-! The central binomial valuation counts base-`p` carries. -/

-- Original proof by @Oceanswave.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/proofs/Erdos396.erdos_396.R1.H2.R2.H1.lean (the same proof script works for this lemma, whose statement has the same shape)
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5.H1 :=
  fun p n hp => by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    simp [two_mul, Finset.Ico_add_one_right_eq_Icc]
