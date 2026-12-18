import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  have bound (r a s m : Nat) (hm : m ≤ a * s / r) :
      m * (r + a) / (s + m) ≤ a := by
    have hb : m * r ≤ a * s := Nat.le_trans
      (Nat.mul_le_mul_right r hm) (Nat.div_mul_le_self _ _)
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm m a, Nat.mul_comm m r,
      Nat.mul_comm s a] at *
    omega
  by_cases hs : p.shares = 0
  · obtain ⟨h0, h1⟩ := hempty hs
    simp only [addLiq, hs, ite_true, removeLiq, Nat.min_self,
      h0, h1, Nat.zero_add]
    constructor <;> apply Nat.div_le_of_le_mul <;> exact Nat.le_refl _
  · simp only [addLiq, hs, ite_false, removeLiq]
    rw [Nat.min_eq_left (Nat.le_add_left _ _)]
    exact ⟨bound _ _ _ _ (Nat.min_le_left _ _),
      bound _ _ _ _ (Nat.min_le_right _ _)⟩
