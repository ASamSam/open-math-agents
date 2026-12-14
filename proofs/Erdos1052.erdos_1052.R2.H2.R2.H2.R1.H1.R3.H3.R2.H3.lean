import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H3_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H3.R2.H3 | PR 94899 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3v2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H1.R2.H3.lean (proof of this lemma)
theorem H3 : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  constructor
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [pow_succ]
    omega
  · exact ⟨2 ^ k, by ring⟩

end LB3v2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H3_R2.H3 := LB3v2.H3
