module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_P1
public import CyclicHanoi.N_P2

@[expose] public section

namespace CyclicHanoi

theorem within_empty {α : Type*} [DecidableEq α] (E : Edge α) (a b : α) :
    weightedDistWithin E ∅ a b = if a = b then 0 else E a b := by
  classical
  apply (natCost_eq_iff _ _).2
  constructor
  · intro k hk
    rcases hk with ⟨hab, hk⟩ | ⟨xs, hxs, hw⟩
    · subst b
      simp
    · have hx : xs = [] := by
        cases xs with
        | nil => rfl
        | cons x xs => exact False.elim (hxs x (by simp))
      subst xs
      simp only [List.nil_append, pathWeight, add_zero] at hw
      split_ifs with hab
      · exact bot_le
      · exact le_of_eq hw
  · intro k hk
    split_ifs at hk with hab
    · left
      refine ⟨hab, ?_⟩
      simpa using hk.symm
    · right
      refine ⟨[], by simp, ?_⟩
      simpa [pathWeight] using hk

lemma aux_F1_path_mono {α : Type*} (E : Edge α) {S T : Set α}
    (hST : S ⊆ T) {a b : α} {k : ℕ}
    (h : WeightedPathWithin E S a b k) : WeightedPathWithin E T a b k := by
  rcases h with h | ⟨xs, hxs, hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨xs, fun x hx => hST (hxs x hx), hw⟩

lemma aux_F1_dist_le_path {α : Type*} (E : Edge α) (S : Set α)
    (a b : α) (k : ℕ) (h : WeightedPathWithin E S a b k) :
    weightedDistWithin E S a b ≤ (k : ℕ∞) := by
  exact ((natCost_eq_iff _ _).1 rfl).1 k h

lemma aux_F1_dist_mono {α : Type*} (E : Edge α) {S T : Set α}
    (hST : S ⊆ T) (a b : α) :
    weightedDistWithin E T a b ≤ weightedDistWithin E S a b := by
  cases h : weightedDistWithin E S a b using ENat.recTopCoe with
  | top => simp
  | coe k =>
    apply aux_F1_dist_le_path
    apply aux_F1_path_mono E hST
    exact ((natCost_eq_iff _ _).1 rfl).2 k h

lemma aux_F1_path_append {α : Type*} (E : Edge α) (S : Set α)
    {a b c : α} {k l : ℕ}
    (h₁ : WeightedPathWithin E S a b k) (h₂ : WeightedPathWithin E S b c l)
    (hb : b ∈ S) : WeightedPathWithin E S a c (k + l) := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨xs, hxs, hwx⟩
  · simpa using h₂
  rcases h₂ with ⟨rfl, rfl⟩ | ⟨ys, hys, hwy⟩
  · simpa [WeightedPathWithin] using (Or.inr ⟨xs, hxs, hwx⟩ : WeightedPathWithin E S a b k)
  · right
    refine ⟨xs ++ b :: ys, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hxs x hx
      · exact hb
      · exact hys x hx
    · simp only [List.append_assoc, List.cons_append]
      rw [pathWeight_append, hwx, hwy, Nat.cast_add]

lemma aux_F1_insert_upper {α : Type*} (E : Edge α) (S : Set α) (p a b : α) :
    weightedDistWithin E (insert p S) a b ≤
      min (weightedDistWithin E S a b)
        (weightedDistWithin E S a p + weightedDistWithin E S p b) := by
  apply le_min
  · exact aux_F1_dist_mono E (Set.subset_insert p S) a b
  · cases h₁ : weightedDistWithin E S a p using ENat.recTopCoe with
    | top => simp
    | coe k =>
      cases h₂ : weightedDistWithin E S p b using ENat.recTopCoe with
      | top => simp
      | coe l =>
        rw [← Nat.cast_add]
        apply aux_F1_dist_le_path
        apply aux_F1_path_append E (insert p S) (b := p) _ _ (by simp)
        · apply aux_F1_path_mono E (Set.subset_insert p S)
          exact ((natCost_eq_iff _ _).1 rfl).2 k h₁
        · apply aux_F1_path_mono E (Set.subset_insert p S)
          exact ((natCost_eq_iff _ _).1 rfl).2 l h₂

lemma aux_F1_direct {α : Type*} (E : Edge α) (S : Set α) (a b : α) :
    weightedDistWithin E S a b ≤ E a b := by
  cases h : E a b using ENat.recTopCoe with
  | top => simp
  | coe k =>
    apply aux_F1_dist_le_path
    right
    exact ⟨[], by simp, by simpa [pathWeight] using h⟩

lemma aux_F1_self {α : Type*} (E : Edge α) (S : Set α) (a : α) :
    weightedDistWithin E S a a = 0 := by
  apply le_antisymm
  · exact aux_F1_dist_le_path E S a a 0 (Or.inl ⟨rfl, rfl⟩)
  · exact bot_le

lemma aux_F1_prefix {α : Type*} (E : Edge α) (S : Set α) (a x b : α)
    (hx : x ∈ S) :
    weightedDistWithin E S a b ≤ E a x + weightedDistWithin E S x b := by
  cases h₁ : E a x using ENat.recTopCoe with
  | top => simp
  | coe k =>
    cases h₂ : weightedDistWithin E S x b using ENat.recTopCoe with
    | top => simp
    | coe l =>
      rw [← Nat.cast_add]
      apply aux_F1_dist_le_path
      apply aux_F1_path_append E S (b := x) _ _ hx
      · right
        exact ⟨[], by simp, by simpa [pathWeight] using h₁⟩
      · exact ((natCost_eq_iff _ _).1 rfl).2 l h₂

lemma aux_F1_walk_lower {α : Type*} (E : Edge α) (S : Set α) (p b : α)
    (xs : List α) (hxs : ∀ x ∈ xs, x ∈ insert p S) (a : α) :
    min (weightedDistWithin E S a b)
      (weightedDistWithin E S a p + weightedDistWithin E S p b) ≤
        pathWeight E a (xs ++ [b]) := by
  induction xs generalizing a with
  | nil =>
    simpa [pathWeight] using le_trans (min_le_left _ _) (aux_F1_direct E S a b)
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have ht : ∀ y ∈ xs, y ∈ insert p S := by
      intro y hy
      exact hxs y (by simp [hy])
    have hh := ih ht x
    simp only [List.cons_append, pathWeight]
    rcases Set.mem_insert_iff.mp hx with hp | hx
    · subst x
      have hh' : weightedDistWithin E S p b ≤ pathWeight E p (xs ++ [b]) := by
        simpa [aux_F1_self] using hh
      calc
        _ ≤ weightedDistWithin E S a p + weightedDistWithin E S p b := min_le_right _ _
        _ ≤ E a p + pathWeight E p (xs ++ [b]) :=
          add_le_add (aux_F1_direct E S a p) hh'
    · calc
        _ ≤ min (E a x + weightedDistWithin E S x b)
            ((E a x + weightedDistWithin E S x p) + weightedDistWithin E S p b) :=
          min_le_min (aux_F1_prefix E S a x b hx)
            (add_le_add_left (aux_F1_prefix E S a x p hx) _)
        _ = E a x + min (weightedDistWithin E S x b)
            (weightedDistWithin E S x p + weightedDistWithin E S p b) := by rw [add_min, add_assoc]
        _ ≤ E a x + pathWeight E x (xs ++ [b]) := by gcongr

theorem within_insert {α : Type*} (E : Edge α) (S : Set α) (p a b : α) :
    weightedDistWithin E (insert p S) a b =
      min (weightedDistWithin E S a b)
        (weightedDistWithin E S a p + weightedDistWithin E S p b) := by
  apply le_antisymm
  · exact aux_F1_insert_upper E S p a b
  · cases h : weightedDistWithin E (insert p S) a b using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      have hp := ((natCost_eq_iff _ _).1 rfl).2 k h
      rcases hp with ⟨hab, hk⟩ | ⟨xs, hxs, hw⟩
      · subst b
        subst k
        simp [aux_F1_self]
      · rw [← hw]
        exact aux_F1_walk_lower E S p b xs hxs a

end CyclicHanoi
