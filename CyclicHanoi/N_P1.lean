module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi

theorem natCost_eq_iff (P : ℕ → Prop) (d : ℕ∞) :
    natCost P = d ↔
      (∀ k, P k → d ≤ (k : ℕ∞)) ∧ (∀ k : ℕ, d = (k : ℕ∞) → P k) := by
  classical
  constructor
  · intro h
    constructor
    · intro k hk
      rw [← h]
      exact sInf_le ⟨k, hk, rfl⟩
    · intro k hk
      by_cases hp : ∃ n, P n
      · have hs : ((fun n : ℕ => (n : ℕ∞)) '' {n | P n}).Nonempty := by
          obtain ⟨n, hn⟩ := hp
          exact ⟨(n : ℕ∞), n, hn, rfl⟩
        have hm := csInf_mem hs
        change natCost P ∈ _ at hm
        rw [h, hk] at hm
        obtain ⟨n, hn, he⟩ := hm
        change (n : ℕ∞) = (k : ℕ∞) at he
        have : n = k := by exact_mod_cast he
        simpa [this] using hn
      · have : natCost P = ⊤ := by
          simp [natCost, not_exists.mp hp]
        rw [this] at h
        have : (⊤ : ℕ∞) = (k : ℕ∞) := h.trans hk
        exact False.elim (ENat.natCast_ne_top k this.symm)
  · rintro ⟨hl, ha⟩
    apply le_antisymm
    · cases d with
      | top => exact le_top
      | coe k =>
        exact sInf_le ⟨k, ha k rfl, rfl⟩
    · apply le_sInf
      rintro _ ⟨k, hk, rfl⟩
      exact hl k hk

end CyclicHanoi
