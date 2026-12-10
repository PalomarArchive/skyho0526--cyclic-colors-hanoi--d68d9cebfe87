module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_P1

@[expose] public section

namespace CyclicHanoi

lemma aux_D1_state (s : State 1) : s = tower 1 (s 0).1 (s 0).2 := by
  funext d
  have : d = 0 := Subsingleton.elim _ _
  subst d
  exact Prod.mk.eta.symm

lemma aux_D1_move (f : Mask) (a b : Tower) :
    RestrictedMove f (tower 1 a.1 a.2) (tower 1 b.1 b.2) ↔
      unitEdge f a b = 1 := by
  classical
  rcases a with ⟨ap, ac⟩
  rcases b with ⟨bp, bc⟩
  simp only [unitEdge, ite_eq_left_iff]
  norm_num
  constructor
  · rintro ⟨⟨d, p, hm, ht⟩, hs, he⟩
    have hd : d = 0 := Subsingleton.elim _ _
    subst d
    have hval := congrFun ht 0
    simp only [moveDisk, Function.update_self, tower] at hval
    have hp : bp = p := congrArg Prod.fst hval
    have hc : bc = ac + 1 := congrArg Prod.snd hval
    subst p
    exact ⟨hs 0, he 0, Ne.symm hm.2.1, hc⟩
  · rintro ⟨ha, hb, hp, hc⟩
    refine ⟨⟨0, bp, ?_, ?_⟩, ?_, ?_⟩
    · refine ⟨?_, Ne.symm hp, ?_, ?_⟩
      · intro d e h; rfl
      · intro e h; exact Fin.zero_le e
      · intro e h
        have : e = 0 := Subsingleton.elim _ _
        subst e
        simp only [tower] at h
        exact (hp h).elim
    · funext d
      have : d = 0 := Subsingleton.elim _ _
      subst d
      simp [moveDisk, tower, hc]
    · intro d; exact ha
    · intro d; exact hb

lemma aux_D1_edge (f : Mask) (a b : Tower) (h : unitEdge f a b ≠ ⊤) :
    unitEdge f a b = 1 := by
  unfold unitEdge at *
  split <;> simp_all

lemma aux_D1_forward (f : Mask) (a b : Tower) (k : ℕ)
    (h : PathOfLength (RestrictedMove f) k (tower 1 a.1 a.2) (tower 1 b.1 b.2)) :
    WeightedPath (unitEdge f) a b k := by
  induction k generalizing a with
  | zero =>
    have hab : a = b := by
      have h0 := congrFun h 0
      simpa [tower] using h0
    exact Or.inl ⟨hab, rfl⟩
  | succ k ih =>
    rcases h with ⟨u, hu, ht⟩
    let c : Tower := u 0
    have hc : u = tower 1 c.1 c.2 := aux_D1_state u
    rw [hc] at hu ht
    have he := (aux_D1_move f a c).1 hu
    rcases ih c ht with ⟨hcb, hk⟩ | ⟨mid, hm, hw⟩
    · subst c
      subst k
      right
      refine ⟨[], by simp, ?_⟩
      simpa [pathWeight] using hcb ▸ he
    · right
      refine ⟨c :: mid, by simp, ?_⟩
      simp only [List.cons_append, pathWeight, he, hw, Nat.cast_succ]
      simp [add_comm]

lemma aux_D1_backward_list (f : Mask) (a b : Tower) (mid : List Tower) (k : ℕ)
    (h : pathWeight (unitEdge f) a (mid ++ [b]) = (k : ℕ∞)) :
    PathOfLength (RestrictedMove f) k (tower 1 a.1 a.2) (tower 1 b.1 b.2) := by
  induction mid generalizing a k with
  | nil =>
    simp only [List.nil_append, pathWeight, add_zero] at h
    have he : unitEdge f a b = 1 := aux_D1_edge f a b (by rw [h]; exact ENat.natCast_ne_top k)
    have hk : k = 1 := by simpa [he] using h.symm
    subst k
    exact ⟨tower 1 b.1 b.2, (aux_D1_move f a b).2 he, rfl⟩
  | cons c mid ih =>
    simp only [List.cons_append, pathWeight] at h
    have hne : unitEdge f a c + pathWeight (unitEdge f) c (mid ++ [b]) ≠ ⊤ := by
      rw [h]; exact ENat.natCast_ne_top k
    have hn : unitEdge f a c ≠ ⊤ ∧ pathWeight (unitEdge f) c (mid ++ [b]) ≠ ⊤ := by
      constructor
      · intro hh; exact hne (ENat.add_eq_top.mpr (Or.inl hh))
      · intro hh; exact hne (ENat.add_eq_top.mpr (Or.inr hh))
    have he := aux_D1_edge f a c hn.1
    obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp hn.2
    have hk : k = l + 1 := by
      rw [he, ← hl] at h
      exact_mod_cast (by simpa [add_comm] using h.symm : (k : ℕ∞) = ((l + 1 : ℕ) : ℕ∞))
    subst k
    exact ⟨tower 1 c.1 c.2, (aux_D1_move f a c).2 he, ih c l hl.symm⟩

theorem one_disk_distance (f : Mask) (a b : Tower)
    (ha : TowerAllowed f a) (hb : TowerAllowed f b) :
    towerDist 1 f a b = weightedDist (unitEdge f) a b := by
  unfold towerDist
  simp only [ha, hb, and_self, ↓reduceIte]
  unfold weightedDist weightedDistWithin
  congr 1
  funext k
  apply propext
  constructor
  · exact aux_D1_forward f a b k
  · rintro (⟨hab, hk⟩ | ⟨mid, hm, hw⟩)
    · subst b
      subst k
      rfl
    · exact aux_D1_backward_list f a b mid k hw

end CyclicHanoi
