module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_E0
public import CyclicHanoi.N_E1
public import CyclicHanoi.N_E2
public import CyclicHanoi.N_E3
public import CyclicHanoi.N_I2
public import CyclicHanoi.N_I3

@[expose] public section

namespace CyclicHanoi

theorem reduction_on_cone (coeffs : Fin 3 → ℕ) :
    reduceDist (modelMatrix (combineParams coeffs)) (combineParams coeffs).z =
      modelMatrix (paramStep (combineParams coeffs)) := by
  funext f a b
  let E : Fin 3 → Edge Layer := fun i => reductionEdges (modelMatrix (rays i)) (rays i).z f
  let c : Fin 3 → ℕ∞ := fun i => modelMatrix (paramStep (rays i)) f a b
  have hr (i : Fin 3) : reduceDist (modelMatrix (rays i)) (rays i).z f a b = c i := by
    fin_cases i
    · exact congrFun (congrFun (congrFun ray0_table f) a) b
    · exact congrFun (congrFun (congrFun ray1_table f) a) b
    · exact congrFun (congrFun (congrFun ray2_table f) a) b
  by_cases h : TowerAllowed f a ∧ TowerAllowed f b
  · have he : ∀ i, weightedDist (E i) (a, a) (b, b) = c i := by
      intro i
      simpa [reduceDist, h, E] using hr i
    have hs : weightedDist (blendEdges E (fun _ => 1)) (a, a) (b, b) =
        blendValue c (fun _ => 1) := by
      have ht := congrFun (congrFun (congrFun raySum_table f) a) b
      have hm := (matrix_blend f a b).2 (fun _ => 1)
      have hb := (reduction_blend f).2 (fun _ => 1)
      change reduceDist (modelMatrix (combineParams (fun _ => 1)))
        (combineParams (fun _ => 1)).z f a b = _ at ht
      rw [reduceDist, if_pos h, hb] at ht
      unfold raySum at ht
      rw [hm] at ht
      exact ht
    rw [reduceDist, if_pos h, (reduction_blend f).2 coeffs,
      (matrix_blend f a b).2 coeffs]
    exact blend_distance E (a, a) (b, b) c (reduction_blend f).1
      (matrix_blend f a b).1 he hs coeffs
  · have htop : c 0 = ⊤ := by
      have ht := hr 0
      simp [reduceDist, h] at ht
      exact ht.symm
    rw [reduceDist, if_neg h, (matrix_blend f a b).2 coeffs]
    simp [blendValue, ← htop, c]

end CyclicHanoi
