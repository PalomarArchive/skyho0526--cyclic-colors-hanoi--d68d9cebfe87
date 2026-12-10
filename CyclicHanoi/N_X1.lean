module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi

lemma aux_X1_recurrence (k : ℕ) : x (k + 2) = 2 * (x (k + 1) + x k) := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  unfold x
  field_simp
  rw [pow_add, pow_add, pow_add, pow_add]
  ring_nf at hs ⊢
  rw [hs]
  ring

theorem xNat_eq_x (k : ℕ) : (xNat k : ℝ) = x k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [xNat, x]
  | one =>
    have hn : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    simp only [xNat, Nat.cast_one, x, pow_one]
    field_simp
    ring
  | more k h₀ h₁ =>
    rw [xNat, Nat.cast_mul, Nat.cast_add, h₁, h₀, aux_X1_recurrence]
    norm_num

end CyclicHanoi
