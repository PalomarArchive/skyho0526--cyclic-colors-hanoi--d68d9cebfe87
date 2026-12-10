module

public import CyclicHanoi.CertThree
public import CyclicHanoi.N_D1
public import CyclicHanoi.N_D6

@[expose] public section

namespace CyclicHanoi

-- B2
theorem base_three_table : towerDist 3 = modelMatrix (rays 0) := by
  have hone : towerDist 1 = CertOne.certifiedMatrix :=
    (DistanceCertificates.towerDist_one_of one_disk_distance).trans CertOne.exactDistances
  have htwo : towerDist 2 = CertTwo.certifiedMatrix := by
    calc
      _ = reduceDist (towerDist 1) 1 := towerDist_succ 1 (by decide)
      _ = reduceDist CertOne.certifiedMatrix 1 := by rw [hone]
      _ = _ := CertTwo.exactDistances
  calc
    _ = reduceDist (towerDist 2) 1 := towerDist_succ 2 (by decide)
    _ = reduceDist CertTwo.certifiedMatrix 1 := by rw [htwo]
    _ = _ := CertThree.exactDistances

end CyclicHanoi
