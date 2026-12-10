module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_D6
public import CyclicHanoi.N_B2
public import CyclicHanoi.N_I4
public import CyclicHanoi.N_X2

@[expose] public section

namespace CyclicHanoi

lemma aux_G1_step (m : ℕ) : paramStep (sequenceParams m) = sequenceParams (m + 1) := by
  simp [paramStep, sequenceParams, xNat, Nat.add_comm]

theorem towerDist_formula (m : ℕ) :
    towerDist (m + 3) = modelMatrix (sequenceParams m) := by
  induction m with
  | zero =>
      simpa [sequenceParams, rays, xNat] using base_three_table
  | succ m ih =>
      obtain ⟨coeffs, hc⟩ := sequence_in_cone m
      calc
        towerDist (Nat.succ m + 3) = towerDist ((m + 3) + 1) := by congr 1
        _ = reduceDist (towerDist (m + 3)) 1 := towerDist_succ (m + 3) (by omega)
        _ = reduceDist (modelMatrix (sequenceParams m)) 1 := by rw [ih]
        _ = reduceDist (modelMatrix (combineParams coeffs)) (combineParams coeffs).z := by
          rw [← hc]
          rfl
        _ = modelMatrix (paramStep (combineParams coeffs)) := reduction_on_cone coeffs
        _ = modelMatrix (sequenceParams (Nat.succ m)) := by rw [← hc, aux_G1_step]

end CyclicHanoi
