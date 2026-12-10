module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi

theorem pathOfLength_append {α : Type*} {R : α → α → Prop}
    {a b c : α} {k l : ℕ}
    (h₁ : PathOfLength R k a b) (h₂ : PathOfLength R l b c) :
    PathOfLength R (k + l) a c := by
  induction k generalizing a with
  | zero =>
    simp only [PathOfLength] at h₁
    subst a
    simpa using h₂
  | succ k ih =>
    obtain ⟨u, hu, ht⟩ := h₁
    rw [Nat.succ_add]
    change ∃ u, R a u ∧ PathOfLength R (k + l) u c
    exact ⟨u, hu, ih ht⟩

theorem pathWeight_append {α : Type*} (E : Edge α) (a b : α)
    (xs ys : List α) :
    pathWeight E a (xs ++ b :: ys) = pathWeight E a (xs ++ [b]) + pathWeight E b ys := by
  induction xs generalizing a with
  | nil => simp [pathWeight]
  | cons x xs ih =>
    simp only [List.cons_append, pathWeight]
    rw [ih, add_assoc]

end CyclicHanoi
