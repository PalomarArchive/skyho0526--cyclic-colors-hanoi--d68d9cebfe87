module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_P2

@[expose] public section

namespace CyclicHanoi

lemma aux_I1_blend_add (x y : Fin 3 → ℕ∞) (c : Fin 3 → ℕ)
    (hx : ∀ i, x i = ⊤ ↔ x 0 = ⊤)
    (hy : ∀ i, y i = ⊤ ↔ y 0 = ⊤) :
    blendValue x c + blendValue y c = blendValue (fun i => x i + y i) c := by
  by_cases h : x 0 = ⊤
  · simp [blendValue, h]
  by_cases k : y 0 = ⊤
  · simp [blendValue, h, k]
  have hx' : ∀ i, x i ≠ ⊤ := fun i hi => h ((hx i).mp hi)
  have hy' : ∀ i, y i ≠ ⊤ := fun i hi => k ((hy i).mp hi)
  simp only [blendValue, h, k, ENat.add_eq_top, false_or, ite_false,
    ENat.toNat_add (hx' _) (hy' _), sumThree, ← Nat.cast_add]
  congr 1
  ring

lemma aux_I1_path_support {α : Type*} (E : Fin 3 → Edge α)
    (support : ∀ i v w, E i v w = ⊤ ↔ E 0 v w = ⊤)
    (tail : List α) : ∀ (a : α) i,
    pathWeight (E i) a tail = ⊤ ↔ pathWeight (E 0) a tail = ⊤ := by
  induction tail with
  | nil => simp [pathWeight]
  | cons b tail ih =>
    intro a i
    simp only [pathWeight, ENat.add_eq_top, support i a b, ih b i]

theorem blend_pathWeight {α : Type*} (E : Fin 3 → Edge α) (a : α) (tail : List α)
    (support : ∀ i v w, E i v w = ⊤ ↔ E 0 v w = ⊤) (coeffs : Fin 3 → ℕ) :
    pathWeight (blendEdges E coeffs) a tail =
      blendValue (fun i => pathWeight (E i) a tail) coeffs := by
  induction tail generalizing a with
  | nil => simp [pathWeight, blendValue, sumThree]
  | cons b tail ih =>
    simp only [pathWeight, blendEdges, ih]
    exact aux_I1_blend_add _ _ coeffs (fun i => support i a b)
      (aux_I1_path_support E support tail b)

end CyclicHanoi
