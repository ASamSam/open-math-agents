import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1

/-!
# Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1.H1

Each Kummer term `⌊2n/p^j⌋ - 2⌊n/p^j⌋` equals the carry indicator `[p ^ j ≤ 2 (n % p ^ j)]`, so the number of carries equals the sum of Kummer terms.
-/

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1
-- Credit: @SulkBash

open Finset in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H2.lean (the same proof script works for this lemma, whose statement has the same shape)
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  simp [two_mul, Nat.add_div (pow_pos hp.pos j)]
