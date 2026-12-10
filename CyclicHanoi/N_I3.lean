module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi

lemma aux_I3_support (l : CostLabel) (i : Fin 3) (step : Bool) :
    labelValue (if step then paramStep (rays i) else rays i) l = ⊤ ↔
    labelValue (if step then paramStep (rays 0) else rays 0) l = ⊤ := by
  fin_cases i <;> cases step <;> cases l <;> decide

lemma aux_I3_label (l : CostLabel) (c : Fin 3 → ℕ) (step : Bool) :
    labelValue (if step then paramStep (combineParams c) else combineParams c) l =
      blendValue (fun i => labelValue (if step then paramStep (rays i) else rays i) l) c := by
  cases step <;> cases l <;>
    simp [labelValue, blendValue, sumThree, combineParams, paramStep, rays] <;>
    norm_cast <;> omega

theorem reduction_blend (f : Mask) :
    (∀ i v w,
      reductionEdges (modelMatrix (rays i)) (rays i).z f v w = ⊤ ↔
      reductionEdges (modelMatrix (rays 0)) (rays 0).z f v w = ⊤) ∧
    ∀ coeffs : Fin 3 → ℕ,
      reductionEdges (modelMatrix (combineParams coeffs)) (combineParams coeffs).z f =
        blendEdges (fun i => reductionEdges (modelMatrix (rays i)) (rays i).z f) coeffs := by
  constructor
  · intro i v w
    simp only [reductionEdges]
    split <;> simp_all only
    split
    · exact aux_I3_support _ i false
    · split <;> simp_all [rays]
  · intro coeffs
    funext v w
    simp only [reductionEdges, blendEdges]
    split
    · split
      · exact aux_I3_label _ coeffs false
      · split
        · simp [blendValue, sumThree, combineParams, rays]
        · simp [blendValue]
    · simp [blendValue]

theorem matrix_blend (f : Mask) (a b : Tower) :
    (∀ i,
      modelMatrix (paramStep (rays i)) f a b = ⊤ ↔
      modelMatrix (paramStep (rays 0)) f a b = ⊤) ∧
    ∀ coeffs : Fin 3 → ℕ,
      modelMatrix (paramStep (combineParams coeffs)) f a b =
        blendValue (fun i => modelMatrix (paramStep (rays i)) f a b) coeffs := by
  constructor
  · intro i
    exact aux_I3_support _ i true
  · intro coeffs
    exact aux_I3_label _ coeffs true

end CyclicHanoi
