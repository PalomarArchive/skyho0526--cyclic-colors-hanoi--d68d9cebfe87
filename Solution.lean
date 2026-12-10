module

public import CyclicHanoi

@[expose] public section

namespace CyclicHanoi

theorem cyclic_hanoi_optimal_cost (n : ℕ) (hn : 1 ≤ n) (src dst : Peg) (h : src ≠ dst) (j : Color) :
    ∃ k : ℕ, optimalCost (tower n src 0) (tower n dst j) = (k : ℕ∞) ∧
      (k : ℝ) = expectedCost n j := by
  apply aux_op_R1 <;> assumption

end CyclicHanoi
