module

public import CyclicHanoi.CertTwo
public import CyclicHanoi.N_D1
public import CyclicHanoi.N_D6

@[expose] public section

namespace CyclicHanoi

-- B1
theorem small_unrestricted_table (src dst : Peg) (h : src ≠ dst) (j : Color) :
    towerDist 1 freeMask (src, 0) (dst, j) = (smallMoves 1 j : ℕ∞) ∧
    towerDist 2 freeMask (src, 0) (dst, j) = (smallMoves 2 j : ℕ∞) := by
  have hone : towerDist 1 = CertOne.certifiedMatrix :=
    (DistanceCertificates.towerDist_one_of one_disk_distance).trans CertOne.exactDistances
  have htwo : towerDist 2 = CertTwo.certifiedMatrix := by
    calc
      _ = reduceDist (towerDist 1) 1 := towerDist_succ 1 (by decide)
      _ = reduceDist CertOne.certifiedMatrix 1 := by rw [hone]
      _ = _ := CertTwo.exactDistances
  rw [hone, htwo]
  fin_cases src <;> fin_cases dst <;> fin_cases j <;>
    simp_all only [ne_eq, Fin.isValue, not_true_eq_false]
  all_goals decide +kernel

end CyclicHanoi
