module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_P1
public import CyclicHanoi.N_I1

@[expose] public section

namespace CyclicHanoi

theorem aux_I2_path_support {α : Type*} (E : Fin 3 → Edge α)
    (support : ∀ i v w, E i v w = ⊤ ↔ E 0 v w = ⊤)
    (a : α) (tail : List α) (i : Fin 3) :
    pathWeight (E i) a tail = ⊤ ↔ pathWeight (E 0) a tail = ⊤ := by
  induction tail generalizing a with
  | nil => simp [pathWeight]
  | cons b tail ih => simp only [pathWeight, ENat.add_eq_top, support i a b, ih]

theorem aux_I2_path_data {α : Type*} (E : Fin 3 → Edge α)
    (support : ∀ i v w, E i v w = ⊤ ↔ E 0 v w = ⊤)
    (a : α) (tail : List α) (coeffs : Fin 3 → ℕ)
    (h : pathWeight (E 0) a tail ≠ ⊤) :
    pathWeight (blendEdges E coeffs) a tail =
      (sumThree (fun i => coeffs i * (pathWeight (E i) a tail).toNat) : ℕ∞) := by
  rw [blend_pathWeight E a tail support coeffs]
  simp [blendValue, h]

theorem aux_I2_weighted_data {α : Type*} (E : Fin 3 → Edge α)
    (support : ∀ i v w, E i v w = ⊤ ↔ E 0 v w = ⊤)
    (a b : α) (coeffs : Fin 3 → ℕ) (k : ℕ)
    (h : WeightedPath (blendEdges E coeffs) a b k) :
    ∃ n : Fin 3 → ℕ, (∀ i, WeightedPath (E i) a b (n i)) ∧
      k = sumThree (fun i => coeffs i * n i) ∧
      ∀ cs, WeightedPath (blendEdges E cs) a b (sumThree (fun i => cs i * n i)) := by
  rcases h with h | ⟨middle, hm, hw⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i
      exact Or.inl ⟨h.1, rfl⟩
    · constructor
      · simp [h.2, sumThree]
      · intro cs
        left
        simp [h.1, sumThree]
  · have hfinite : pathWeight (E 0) a (middle ++ [b]) ≠ ⊤ := by
      intro ht
      rw [blend_pathWeight E a (middle ++ [b]) support coeffs] at hw
      simp [blendValue, ht] at hw
    refine ⟨fun i => (pathWeight (E i) a (middle ++ [b])).toNat, ?_, ?_⟩
    · intro i
      right
      refine ⟨middle, hm, ?_⟩
      exact (ENat.natCast_toNat (fun ht => hfinite ((aux_I2_path_support E support a _ i).mp ht))).symm
    · constructor
      · rw [aux_I2_path_data E support a _ coeffs hfinite] at hw
        exact_mod_cast hw.symm
      · intro cs
        right
        exact ⟨middle, hm, aux_I2_path_data E support a _ cs hfinite⟩

theorem blend_distance {α : Type*} (E : Fin 3 → Edge α) (a b : α)
    (c : Fin 3 → ℕ∞)
    (support : ∀ i v w, E i v w = ⊤ ↔ E 0 v w = ⊤)
    (cSupport : ∀ i, c i = ⊤ ↔ c 0 = ⊤)
    (raysExact : ∀ i, weightedDist (E i) a b = c i)
    (sumExact : weightedDist (blendEdges E (fun _ => 1)) a b = blendValue c (fun _ => 1))
    (coeffs : Fin 3 → ℕ) :
    weightedDist (blendEdges E coeffs) a b = blendValue c coeffs := by
  by_cases hc : c 0 = ⊤
  · have hno : ∀ k, ¬ WeightedPath (blendEdges E coeffs) a b k := by
      intro k hk
      obtain ⟨n, hn, _, _⟩ := aux_I2_weighted_data E support a b coeffs k hk
      have hle := ((natCost_eq_iff _ _).mp (raysExact 0)).1 (n 0) (hn 0)
      rw [hc] at hle
      exact (ENat.natCast_ne_top (n 0)) (top_le_iff.mp hle)
    simp only [blendValue, hc, ↓reduceIte]
    apply (natCost_eq_iff _ _).2
    constructor
    · intro k hk
      exact False.elim (hno k hk)
    · intro k hk
      exact False.elim ((ENat.natCast_ne_top k) hk.symm)
  · have hci (i : Fin 3) : c i ≠ ⊤ := fun h => hc ((cSupport i).mp h)
    let d : Fin 3 → ℕ := fun i => (c i).toNat
    have hd (i : Fin 3) : c i = (d i : ℕ∞) := (ENat.natCast_toNat (hci i)).symm
    have hsum : WeightedPath (blendEdges E (fun _ => 1)) a b (sumThree d) := by
      apply ((natCost_eq_iff _ _).mp sumExact).2
      simp [blendValue, hc, sumThree, d]
    obtain ⟨n, hn, hnSum, hcommon⟩ := aux_I2_weighted_data E support a b (fun _ => 1) _ hsum
    have hbound (i : Fin 3) : d i ≤ n i := by
      have hh := ((natCost_eq_iff _ _).mp (raysExact i)).1 (n i) (hn i)
      rw [hd i] at hh
      exact_mod_cast hh
    have heq0 : d 0 = n 0 := by simp [sumThree] at hnSum; have := hbound 0; have := hbound 1; have := hbound 2; omega
    have heq1 : d 1 = n 1 := by simp [sumThree] at hnSum; have := hbound 0; have := hbound 1; have := hbound 2; omega
    have heq2 : d 2 = n 2 := by simp [sumThree] at hnSum; have := hbound 0; have := hbound 1; have := hbound 2; omega
    have hdn : ∀ i, d i = n i := by intro i; fin_cases i <;> assumption
    have htarget : blendValue c coeffs = (sumThree (fun i => coeffs i * d i) : ℕ∞) := by
      simp [blendValue, hc, d]
    rw [htarget]
    apply (natCost_eq_iff _ _).2
    constructor
    · intro k hk
      obtain ⟨m, hm, hkm, _⟩ := aux_I2_weighted_data E support a b coeffs k hk
      have hdm (i : Fin 3) : d i ≤ m i := by
        have hh := ((natCost_eq_iff _ _).mp (raysExact i)).1 (m i) (hm i)
        rw [hd i] at hh
        exact_mod_cast hh
      rw [hkm]
      exact_mod_cast (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (hdm 0))
        (Nat.mul_le_mul_left _ (hdm 1))) (Nat.mul_le_mul_left _ (hdm 2)))
    · intro k hk
      have hk' : sumThree (fun i => coeffs i * d i) = k := by exact_mod_cast hk
      subst k
      have hh := hcommon coeffs
      simpa only [← hdn 0, ← hdn 1, ← hdn 2, sumThree] using hh

end CyclicHanoi
