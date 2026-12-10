module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_F1

@[expose] public section

namespace CyclicHanoi

theorem minDistance_eq (a b : ℕ∞) : minDistance a b = min a b := by
  by_cases ha : a = ⊤
  · simp [minDistance, ha]
  by_cases hb : b = ⊤
  · simp [minDistance, ha, hb]
  lift a to ℕ using ha
  lift b to ℕ using hb
  simp only [minDistance, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast]
  by_cases h : a ≤ b <;> simp [min_def, h, ENat.natCast_le_natCast]

def aux_F2_step {α : Type*} (vs : List α) (table : DistanceTable vs.length)
    (k : Fin vs.length) : DistanceTable vs.length :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    minDistance (distanceEntry table i j) (distanceEntry table i k + distanceEntry table k j)

lemma aux_F2_step_entry {α : Type*} (vs : List α) (t : DistanceTable vs.length)
    (k i j : Fin vs.length) :
    distanceEntry (aux_F2_step vs t k) i j =
      min (distanceEntry t i j) (distanceEntry t i k + distanceEntry t k j) := by
  simp [aux_F2_step, distanceEntry, minDistance_eq]

lemma aux_F2_fold {α : Type*} (vs : List α) (E : Edge α)
    (ks : List (Fin vs.length)) (S : Set α) (t : DistanceTable vs.length)
    (h : ∀ i j, distanceEntry t i j = weightedDistWithin E S vs[i.val] vs[j.val]) :
    ∀ i j, distanceEntry (ks.foldl (aux_F2_step vs) t) i j =
      weightedDistWithin E (S ∪ {x | ∃ k ∈ ks, vs[k.val] = x}) vs[i.val] vs[j.val] := by
  induction ks generalizing S t with
  | nil => simpa using h
  | cons k ks ih =>
    have hstep : ∀ i j, distanceEntry (aux_F2_step vs t k) i j =
        weightedDistWithin E (insert vs[k.val] S) vs[i.val] vs[j.val] := by
      intro i j
      rw [aux_F2_step_entry, h, h, h, within_insert]
    have hh := ih (insert vs[k.val] S) (aux_F2_step vs t k) hstep
    simpa only [List.foldl_cons] using (show ∀ i j,
        distanceEntry (ks.foldl (aux_F2_step vs) (aux_F2_step vs t k)) i j =
          weightedDistWithin E (S ∪ {x | ∃ q ∈ k :: ks, vs[q.val] = x}) vs[i.val] vs[j.val] by
      have hs : insert vs[k.val] S ∪ {x | ∃ q ∈ ks, vs[q.val] = x} =
          S ∪ {x | ∃ q ∈ k :: ks, vs[q.val] = x} := by
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_cons]
        constructor
        · rintro ((hx | hx) | ⟨q, hq, he⟩)
          · exact Or.inr ⟨k, Or.inl rfl, hx.symm⟩
          · exact Or.inl hx
          · exact Or.inr ⟨q, Or.inr hq, he⟩
        · rintro (hx | ⟨q, (rfl | hq), he⟩)
          · exact Or.inl (Or.inr hx)
          · exact Or.inl (Or.inl he.symm)
          · exact Or.inr ⟨q, hq, he⟩
      simpa only [hs] using hh)

theorem floyd_correct {α : Type*} [DecidableEq α] (vs : List α)
    (complete : ∀ a : α, a ∈ vs) (E : Edge α) (a b : α) :
    floydDist vs E a b = weightedDist E a b := by
  have ha : vs.idxOf a < vs.length := List.idxOf_lt_length_iff.mpr (complete a)
  have hb : vs.idxOf b < vs.length := List.idxOf_lt_length_iff.mpr (complete b)
  let initial : DistanceTable vs.length := Vector.ofFn fun i => Vector.ofFn fun j =>
    if vs[i.val] = vs[j.val] then 0 else E vs[i.val] vs[j.val]
  have hinit : ∀ i j, distanceEntry initial i j =
      weightedDistWithin E ∅ vs[i.val] vs[j.val] := by
    intro i j
    simp [initial, distanceEntry, within_empty]
  have hset : (∅ : Set α) ∪ {x | ∃ k ∈ List.finRange vs.length, vs[k.val] = x} = Set.univ := by
    ext x
    simp only [Set.empty_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, List.mem_finRange, true_and]
    exact ⟨⟨vs.idxOf x, List.idxOf_lt_length_iff.mpr (complete x)⟩, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (complete x))⟩
  have hh := aux_F2_fold vs E (List.finRange vs.length) ∅ initial hinit
    ⟨vs.idxOf a, ha⟩ ⟨vs.idxOf b, hb⟩
  simp only [hset, List.getElem_idxOf] at hh
  simp only [floydDist, floydEntry, dif_pos ha, dif_pos hb]
  change distanceEntry ((List.finRange vs.length).foldl (aux_F2_step vs) initial)
    ⟨vs.idxOf a, ha⟩ ⟨vs.idxOf b, hb⟩ = weightedDistWithin E Set.univ a b
  exact hh

end CyclicHanoi
