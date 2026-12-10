module

public import CyclicHanoi.N_P1
public import CyclicHanoi.N_P2
public import CyclicHanoi.N_U0
public import CyclicHanoi.N_D1
public import CyclicHanoi.N_D2
public import CyclicHanoi.N_D3
public import CyclicHanoi.N_D4
public import CyclicHanoi.N_D5
public import CyclicHanoi.N_D6
public import CyclicHanoi.N_F1
public import CyclicHanoi.N_F2
public import CyclicHanoi.N_F3
public import CyclicHanoi.N_B1
public import CyclicHanoi.N_B2
public import CyclicHanoi.N_E0
public import CyclicHanoi.N_E1
public import CyclicHanoi.N_E2
public import CyclicHanoi.N_E3
public import CyclicHanoi.N_I1
public import CyclicHanoi.N_I2
public import CyclicHanoi.N_I3
public import CyclicHanoi.N_I4
public import CyclicHanoi.N_X1
public import CyclicHanoi.N_X2
public import CyclicHanoi.N_G1
public import CyclicHanoi.N_G2
public import CyclicHanoi.N_G3

@[expose] public section

namespace CyclicHanoi

theorem aux_op_R1 (n : ℕ) (hn : 1 ≤ n) (src dst : Peg) (h : src ≠ dst) (j : Color) :
    ∃ k : ℕ, optimalCost (tower n src 0) (tower n dst j) = (k : ℕ∞) ∧
      (k : ℝ) = expectedCost n j := by
  rw [← unrestricted_cost n src dst j]
  rcases n with _ | _ | _ | m
  · omega
  · exact ⟨smallMoves 1 j, (small_unrestricted_table src dst h j).1, (small_expected j).1⟩
  · exact ⟨smallMoves 2 j, (small_unrestricted_table src dst h j).2, (small_expected j).2⟩
  · change ∃ k : ℕ, towerDist (m + 3) freeMask (src, 0) (dst, j) = (k : ℕ∞) ∧
        (k : ℝ) = expectedCost (m + 3) j
    rw [towerDist_formula]
    exact model_expected m src dst h j


end CyclicHanoi
