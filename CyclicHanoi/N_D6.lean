module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_P1
public import CyclicHanoi.N_D4
public import CyclicHanoi.N_D5

@[expose] public section

namespace CyclicHanoi

lemma aux_D6_cost_le (P Q : ℕ → Prop)
    (h : ∀ l, Q l → ∃ k, k ≤ l ∧ P k) : natCost P ≤ natCost Q := by
  unfold natCost
  apply le_sInf
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨k, hkl, hk⟩ := h l hl
  exact le_trans (sInf_le ⟨k, hk, rfl⟩) (by
    change (k : ℕ∞) ≤ (l : ℕ∞)
    exact_mod_cast hkl)

lemma aux_D6_layer_tower (m : ℕ) (a : Tower) :
    layerState m (a, a) = tower (m + 1) a.1 a.2 := by
  funext i
  simp only [layerState, attach, tower]
  exact Fin.lastCases (by simp) (fun _ => by simp [tower]) i

lemma aux_D6_allowed (f : Mask) (a : Tower) (ha : TowerAllowed f a) :
    LayerAllowed f (a, a) := by
  refine ⟨ha, ?_⟩
  simp [TowerAllowed, pin]

theorem towerDist_succ (m : ℕ) (hm : 1 ≤ m) :
    towerDist (m + 1) = reduceDist (towerDist m) 1 := by
  funext f a b
  by_cases hab : TowerAllowed f a ∧ TowerAllowed f b
  · simp only [towerDist, reduceDist, hab, weightedDist, weightedDistWithin]
    apply le_antisymm
    · apply aux_D6_cost_le
      intro k hk
      refine ⟨k, le_rfl, ?_⟩
      simpa only [aux_D6_layer_tower] using
        (expand_reduction_path hm f (a, a) (b, b) hk)
    · apply aux_D6_cost_le
      intro l hl
      apply compress_reduction_path hm f (a, a) (b, b)
        (aux_D6_allowed f a hab.1) (aux_D6_allowed f b hab.2)
      simpa only [aux_D6_layer_tower] using hl
  · simp [towerDist, reduceDist, hab]

end CyclicHanoi
