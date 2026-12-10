module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi

lemma aux_X2_step (c : Fin 3 → ℕ) :
    paramStep (combineParams c) =
      combineParams (fun i => if i = 0 then c 0 else if i = 1 then c 1 + 3 * c 2 else c 0 + c 1 + c 2) := by
  simp [paramStep, combineParams, sumThree, rays]
  constructor <;> ring

lemma aux_X2_sequence_step (m : ℕ) :
    sequenceParams (m + 1) = paramStep (sequenceParams m) := by
  simp [sequenceParams, paramStep, xNat]

theorem sequence_in_cone (m : ℕ) :
    ∃ coeffs : Fin 3 → ℕ, sequenceParams m = combineParams coeffs := by
  induction m with
  | zero =>
      refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
      simp [sequenceParams, combineParams, sumThree, rays, xNat]
  | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨fun i => if i = 0 then c 0 else if i = 1 then c 1 + 3 * c 2 else c 0 + c 1 + c 2, ?_⟩
      rw [aux_X2_sequence_step, hc, aux_X2_step]

end CyclicHanoi
