import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R1
-- Credit: @weed1231
-- Kummer's theorem (Mathlib: Nat.factorization_choose') with n + n = 2 n and the bound
-- b = log_p (2 n) + 1 gives equality.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R3.H1.lean (proof of this lemma)
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro p n hp
  simp only [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
