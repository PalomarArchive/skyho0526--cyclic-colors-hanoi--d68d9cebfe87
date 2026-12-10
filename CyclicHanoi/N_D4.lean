module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_P1
public import CyclicHanoi.N_P2
public import CyclicHanoi.N_D2
public import CyclicHanoi.N_D3

@[expose] public section

namespace CyclicHanoi

lemma aux_D4_forget {m k : ℕ} (f : Mask) {P : State m → State m → Prop} {s t : State m}
    (h : PathOfLength (fun u v => RestrictedMove f u v ∧ P u v) k s t) :
    PathOfLength (RestrictedMove f) k s t := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    obtain ⟨u, hu, ht⟩ := h
    exact ⟨u, hu.1, ih ht⟩

lemma aux_D4_edge {m n : ℕ} (hm : 1 ≤ m) (f : Mask) (v w : Layer)
    (h : reductionEdges (towerDist m) 1 f v w = (n : ℕ∞)) :
    PathOfLength (RestrictedMove f) n (layerState m v) (layerState m w) := by
  classical
  unfold reductionEdges at h
  split_ifs at h with hv he hb
  · have ha : TowerAllowed f v.1 := hv.1.1
    have hc : TowerAllowed (pin f v.1) v.2 := hv.1.2
    have hd : TowerAllowed (pin f v.1) w.2 := by simpa [← he] using hv.2.1.2
    have hh : natCost (fun k => PathOfLength (RestrictedMove (pin f v.1)) k
        (tower m v.2.1 v.2.2) (tower m w.2.1 w.2.2)) = (n : ℕ∞) := by
      simpa [towerDist, hc, hd] using h
    have hp := ((natCost_eq_iff _ _).mp hh).2 n rfl
    have hpin := (pinned_path_iff f v.1 ha _ _).2 hp
    have hforget := aux_D4_forget f hpin
    simpa [layerState, ← he] using hforget
  · have hn : n = 1 := by exact_mod_cast h.symm
    subst n
    have hab : v.1 ≠ w.1 := he
    have hs : RestrictedMove f (layerState m v) (layerState m w) := by
      apply (largest_step_iff hm f v.1 w.1 hab _ _).2
      refine ⟨v.2, rfl, ?_, ?_⟩
      · rw [hb.2.2.1]
      · have hw : (w.1, v.2) = w := by
          exact Prod.ext rfl hb.2.2.1
        rw [hw]
        simpa using hb
    exact ⟨_, hs, rfl⟩
  all_goals simp at h

lemma aux_D4_list {m k : ℕ} (hm : 1 ≤ m) (f : Mask) (v : Layer) (xs : List Layer)
    (h : pathWeight (reductionEdges (towerDist m) 1 f) v xs = (k : ℕ∞)) :
    PathOfLength (RestrictedMove f) k (layerState m v)
      (layerState m (xs.getLastD v)) := by
  induction xs generalizing v k with
  | nil =>
    simp [pathWeight] at h
    have hk : k = 0 := by exact_mod_cast h.symm
    subst k
    rfl
  | cons x xs ih =>
    simp only [pathWeight] at h
    have h1 : reductionEdges (towerDist m) 1 f v x ≠ ⊤ := by
      intro ht
      simp [ht] at h
    have h2 : pathWeight (reductionEdges (towerDist m) 1 f) x xs ≠ ⊤ := by
      intro ht
      simp [ht] at h
    have he := ENat.natCast_toNat_eq_self.mpr h1
    have ht := ENat.natCast_toNat_eq_self.mpr h2
    have hk : (reductionEdges (towerDist m) 1 f v x).toNat +
        (pathWeight (reductionEdges (towerDist m) 1 f) x xs).toNat = k := by
      apply ENat.natCast_inj.mp
      simpa [ENat.natCast_add, he, ht] using h
    have hp := aux_D4_edge hm f v x he.symm
    have hq := ih x ht.symm
    rw [← hk]
    cases xs with
    | nil => simpa using pathOfLength_append hp hq
    | cons y ys =>
      simpa [List.getLastD, List.getLast?_eq_getLast_of_ne_nil (show y :: ys ≠ [] by simp)] using pathOfLength_append hp hq

theorem expand_reduction_path {m k : ℕ} (hm : 1 ≤ m) (f : Mask) (v w : Layer)
    (h : WeightedPath (reductionEdges (towerDist m) 1 f) v w k) :
    PathOfLength (RestrictedMove f) k (layerState m v) (layerState m w) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨middle, _, h⟩
  · rfl
  · simpa using aux_D4_list hm f v (middle ++ [w]) h

end CyclicHanoi
