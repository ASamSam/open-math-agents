import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R1

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R2.H2.R2.H1 (identical hypothesis statement).
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R2.H2.R2
-- Kummer (Mathlib: Nat.factorization_choose') with the bound 2 X + 1 > log_p (2 X).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/proofs/Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1.H1.lean (proof of this lemma)
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro p m hp
  have hbound : Nat.log p (m + m) < 2 * m + 1 := by
    simpa [two_mul] using Nat.lt_succ_of_le (Nat.log_le_self p (m + m))
  have hcarry := Nat.factorization_choose' (n := m) (k := m) hp hbound
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using hcarry.le
