module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_X1

@[expose] public section

namespace CyclicHanoi

-- G3
theorem small_expected (j : Color) :
    (smallMoves 1 j : ℝ) = expectedCost 1 j ∧ (smallMoves 2 j : ℝ) = expectedCost 2 j := by
  have h1 : x 1 = 1 := by simpa [xNat] using (xNat_eq_x 1).symm
  have h2 : x 2 = 2 := by simpa [xNat] using (xNat_eq_x 2).symm
  have h3 : x 3 = 6 := by simpa [xNat] using (xNat_eq_x 3).symm
  fin_cases j <;> norm_num [smallMoves, expectedCost, h1, h2, h3]

end CyclicHanoi
