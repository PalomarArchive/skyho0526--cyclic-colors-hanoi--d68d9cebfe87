module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_P1
public import CyclicHanoi.N_P2
public import CyclicHanoi.N_D2
public import CyclicHanoi.N_D3

@[expose] public section

namespace CyclicHanoi

lemma aux_D5_split {α β : Type*} (R : α → α → Prop) (q : α → β)
    {l : ℕ} {s t : α} (h : PathOfLength R l s t) :
    PathOfLength (fun u v => R u v ∧ q u = q s ∧ q v = q s) l s t ∨
    ∃ n p u v, n + 1 + p = l ∧
      PathOfLength (fun x y => R x y ∧ q x = q s ∧ q y = q s) n s u ∧
      R u v ∧ q u = q s ∧ q v ≠ q s ∧ PathOfLength R p v t := by
  classical
  induction l generalizing s with
  | zero =>
      left
      exact h
  | succ l ih =>
      obtain ⟨u, hsu, hut⟩ := h
      by_cases hu : q u = q s
      · rcases ih hut with hfixed | ⟨n, p, x, y, heq, hp, hxy, hx, hy, hrest⟩
        · left
          refine ⟨u, ⟨hsu, rfl, hu⟩, ?_⟩
          simpa only [hu] using hfixed
        · right
          refine ⟨n + 1, p, x, y, ?_, ?_, hxy, ?_, ?_, hrest⟩
          · omega
          · refine ⟨u, ⟨hsu, rfl, hu⟩, ?_⟩
            simpa only [hu] using hp
          · simpa only [hu] using hx
          · simpa only [hu] using hy
      · right
        exact ⟨0, l, s, u, by omega, rfl, hsu, rfl, hu, hut⟩

lemma aux_D5_cost (P : ℕ → Prop) {l : ℕ} (h : P l) :
    ∃ k : ℕ, k ≤ l ∧ natCost P = (k : ℕ∞) := by
  have hle : natCost P ≤ (l : ℕ∞) :=
    ((natCost_eq_iff P (natCost P)).mp rfl).1 l h
  have ht : natCost P ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top l))
  exact ⟨(natCost P).toNat, ENat.toNat_le_of_le_natCast hle, (ENat.natCast_toNat ht).symm⟩

lemma aux_D5_prepend {α : Type*} (E : Edge α) (a b c : α) (j k : ℕ)
    (he : E a b = (j : ℕ∞)) (hp : WeightedPath E b c k) :
    WeightedPath E a c (j + k) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨xs, _, hxs⟩
  · right
    refine ⟨[], ?_, ?_⟩
    · simp
    · simpa [pathWeight] using he
  · right
    refine ⟨b :: xs, ?_, ?_⟩
    · simp
    · simp only [List.cons_append, pathWeight]
      rw [he, hxs]
      simp

lemma aux_D5_fixed {m n : ℕ} (f : Mask) (a x y : Tower)
    (hx : LayerAllowed f (a, x)) (hy : LayerAllowed f (a, y))
    (h : PathOfLength
      (fun u v => RestrictedMove f u v ∧
        u (Fin.last m) = a ∧ v (Fin.last m) = a)
      n (layerState m (a, x)) (layerState m (a, y))) :
    ∃ j : ℕ, j ≤ n ∧
      ((a, x) = (a, y) ∧ j = 0 ∨
       reductionEdges (towerDist m) 1 f (a, x) (a, y) = (j : ℕ∞)) := by
  classical
  by_cases heq : x = y
  · subst y
    exact ⟨0, Nat.zero_le _, Or.inl ⟨rfl, rfl⟩⟩
  · have hp : PathOfLength (RestrictedMove (pin f a)) n
        (tower m x.1 x.2) (tower m y.1 y.2) := by
      apply (pinned_path_iff f a hx.1 _ _).mp
      exact h
    obtain ⟨j, hj, hcost⟩ := aux_D5_cost (fun k => PathOfLength (RestrictedMove (pin f a)) k
      (tower m x.1 x.2) (tower m y.1 y.2)) hp
    refine ⟨j, hj, Or.inr ?_⟩
    have hne : (a, x) ≠ (a, y) := by simpa using heq
    simpa [reductionEdges, hx, hy, hne, towerDist, hx.2, hy.2] using hcost

lemma aux_D5_attach {m : ℕ} (s : State (m + 1)) :
    attach (s (Fin.last m)) (fun i => s i.castSucc) = s := by
  funext i
  refine Fin.lastCases ?_ ?_ i <;> simp [attach]

lemma aux_D5_last {m : ℕ} (v : Layer) :
    layerState m v (Fin.last m) = v.1 := by
  simp [layerState, attach]

lemma aux_D5_big_edge {m : ℕ} (f : Mask) (a b c : Tower)
    (hab : a ≠ b) (h : BigStep f (a, c) (b, c)) :
    reductionEdges (towerDist m) 1 f (a, c) (b, c) = (1 : ℕ∞) := by
  have hne : (a, c) ≠ (b, c) := by simpa using hab
  simp [reductionEdges, h.1, h.2.1, hne, hab, h]

lemma aux_D5_fixed_end {α β : Type*} (R : α → α → Prop) (q : α → β)
    {l : ℕ} {s t : α}
    (h : PathOfLength (fun u v => R u v ∧ q u = q v) l s t) : q s = q t := by
  induction l generalizing s with
  | zero => simpa [PathOfLength] using congrArg q h
  | succ l ih =>
    obtain ⟨u, hu, hut⟩ := h
    exact hu.2.trans (ih hut)

lemma aux_D5_decompose {m : ℕ} (s : State (m + 1)) :
    attach (s (Fin.last m)) (fun d => s d.castSucc) = s := by
  funext d
  refine Fin.lastCases ?_ (fun i => ?_) d <;> simp [attach]

lemma aux_D5_map {α : Type*} {R S : α → α → Prop} {l : ℕ} {s t : α}
    (h : PathOfLength R l s t) (hRS : ∀ u v, R u v → S u v) :
    PathOfLength S l s t := by
  induction l generalizing s with
  | zero => exact h
  | succ l ih =>
    obtain ⟨u, hu, hut⟩ := h
    exact ⟨u, hRS _ _ hu, ih hut⟩

lemma aux_D5_fixed_q {α β : Type*} (R : α → α → Prop) (q : α → β)
    {l : ℕ} {s t : α}
    (h : PathOfLength (fun u v => R u v ∧ q u = q s ∧ q v = q s) l s t) :
    q s = q t := by
  apply aux_D5_fixed_end R q
  exact aux_D5_map h (fun _ _ h => ⟨h.1, h.2.1.trans h.2.2.symm⟩)


theorem compress_reduction_path {m l : ℕ} (hm : 1 ≤ m) (f : Mask) (v w : Layer)
    (hv : LayerAllowed f v) (hw : LayerAllowed f w)
    (h : PathOfLength (RestrictedMove f) l (layerState m v) (layerState m w)) :
    ∃ k : ℕ, k ≤ l ∧ WeightedPath (reductionEdges (towerDist m) 1 f) v w k := by
  classical
  induction l using Nat.strong_induction_on generalizing v with
  | ind l ih =>
    let q : State (m + 1) → Tower := fun s => s (Fin.last m)
    rcases aux_D5_split (RestrictedMove f) q h with hfixed | ⟨n, p, u, t, hlen, hp, hut, hu, ht, hrest⟩
    · have heq : w.1 = v.1 := by
        have he := aux_D5_fixed_q (RestrictedMove f) q hfixed
        simpa [q, aux_D5_last] using he.symm
      cases v with
      | mk a x =>
        cases w with
        | mk b y =>
          simp only at heq
          subst b
          obtain ⟨j, hj, hjpath⟩ := aux_D5_fixed f a x y hv hw (by simpa [q, aux_D5_last] using hfixed)
          rcases hjpath with ⟨he, rfl⟩ | hedge
          · exact ⟨0, by omega, Or.inl ⟨he, rfl⟩⟩
          · exact ⟨j, hj, aux_D5_prepend _ _ _ _ j 0 hedge (Or.inl ⟨rfl, rfl⟩)⟩
    · have hua : u (Fin.last m) = v.1 := by simpa [q, layerState, attach] using hu
      have hta : t (Fin.last m) ≠ v.1 := by simpa [q, layerState, attach] using ht
      let s : State m := fun d => u d.castSucc
      let r : State m := fun d => t d.castSucc
      have ue : u = attach v.1 s := by
        rw [← aux_D5_decompose u, hua]
      have te : t = attach (t (Fin.last m)) r := (aux_D5_decompose t).symm
      have hstep : RestrictedMove f (attach v.1 s) (attach (t (Fin.last m)) r) := by
        rw [← ue, ← te]
        exact hut
      obtain ⟨c, hs, hr, hb⟩ := (largest_step_iff hm f v.1 (t (Fin.last m)) hta.symm s r).mp hstep
      let z : Layer := (v.1, c)
      let z' : Layer := (t (Fin.last m), c)
      have hu' : u = layerState m z := by rw [ue, hs]; rfl
      have ht' : t = layerState m z' := by rw [te, hr, hs]; rfl
      have hp' : PathOfLength (fun u u' => RestrictedMove f u u' ∧ u (Fin.last m) = v.1 ∧ u' (Fin.last m) = v.1)
          n (layerState m v) (layerState m z) := by
        rw [← hu']
        simpa [q, aux_D5_last] using hp
      obtain ⟨j, hj, hjpath⟩ := aux_D5_fixed f v.1 v.2 c hv hb.1 hp'
      have hrest' : PathOfLength (RestrictedMove f) p (layerState m z') (layerState m w) := by
        rw [← ht']
        exact hrest
      obtain ⟨k, hk, hpath⟩ := ih p (by omega) z' hb.2.1 hrest'
      have hne : z ≠ z' := by
        intro hh
        have := congrArg Prod.fst hh
        exact hta this.symm
      have hedge : reductionEdges (towerDist m) 1 f z z' = (1 : ℕ∞) := by
        exact aux_D5_big_edge f v.1 (t (Fin.last m)) c hta.symm hb
      have hpath' := aux_D5_prepend _ z z' w 1 k hedge hpath
      rcases hjpath with ⟨he, rfl⟩ | hedge'
      · have hvz : v = z := by simpa [z] using he
        rw [← hvz] at hpath'
        exact ⟨1 + k, by omega, hpath'⟩
      · exact ⟨j + (1 + k), by omega, aux_D5_prepend _ v z w j (1 + k) hedge' hpath'⟩


end CyclicHanoi
