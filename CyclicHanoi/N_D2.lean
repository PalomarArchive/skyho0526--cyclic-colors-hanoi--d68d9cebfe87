module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi

lemma aux_D2_allowed (f : Mask) (a b : Tower) (ha : TowerAllowed f a) :
    TowerAllowed (pin f a) b ↔ TowerAllowed f b ∧ (b.1 = a.1 → b.2 = a.2) := by
  by_cases h : b.1 = a.1
  · simp only [TowerAllowed, pin, h, Function.update_self, Option.some_ne_none, false_or, Option.some.injEq, true_implies]
    constructor
    · intro hb
      cases b with
      | mk bp bc =>
        simp only at h hb ⊢
        subst bp
        subst bc
        exact ⟨ha, rfl⟩
    · exact fun h => h.2.symm
  · simp [TowerAllowed, pin, Function.update_of_ne h, h]

lemma aux_D2_respects {m : ℕ} (f : Mask) (a : Tower) (ha : TowerAllowed f a) (s : State m) :
    Respects (pin f a) s ↔ Respects f (attach a s) ∧
      ∀ d, (s d).1 = a.1 → (s d).2 = a.2 := by
  simp only [Respects, aux_D2_allowed f a _ ha, forall_and]
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨?_, hc⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [attach] using ha
    · simpa [attach] using hf j
  · rintro ⟨hf, hc⟩
    refine ⟨?_, hc⟩
    intro j
    simpa [attach] using hf j.castSucc

lemma aux_D2_valid {m : ℕ} (a : Tower) (s : State m) :
    Valid (attach a s) ↔ Valid s ∧ ∀ d, (s d).1 = a.1 → (s d).2 = a.2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro d e hde
      simpa [attach] using h d.castSucc e.castSucc (by simpa [attach] using hde)
    · intro d hd
      simpa [attach] using h d.castSucc (Fin.last m) (by simpa [attach] using hd)
  · rintro ⟨hv, hc⟩
    intro d e
    refine Fin.lastCases ?_ (fun d => ?_) d <;> refine Fin.lastCases ?_ (fun e => ?_) e
    · simp [attach]
    · intro h
      simpa [attach] using (hc e (by simpa [attach] using h.symm)).symm
    · intro h
      simpa [attach] using hc d (by simpa [attach] using h)
    · intro h
      simpa [attach] using hv d e (by simpa [attach] using h)

lemma aux_D2_update {m : ℕ} (a : Tower) (s : State m) (d : Disk m) (p : Peg) :
    moveDisk (attach a s) d.castSucc p = attach a (moveDisk s d p) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [moveDisk, attach, (Fin.ne_of_lt d.castSucc_lt_last).symm]
  · by_cases h : j = d <;> simp [moveDisk, attach, h, Function.update_apply]

lemma aux_D2_canmove {m : ℕ} (a : Tower) (s : State m) (d : Disk m) (p : Peg)
    (hc : ∀ e, (s e).1 = a.1 → (s e).2 = a.2)
    (hc' : ∀ e, (moveDisk s d p e).1 = a.1 → (moveDisk s d p e).2 = a.2) :
    CanMove (attach a s) d.castSucc p ↔ CanMove s d p := by
  simp only [CanMove, aux_D2_valid, attach, Fin.lastCases_castSucc, and_assoc]
  constructor
  · intro h
    refine ⟨h.1, h.2.2.1, ?_, ?_⟩
    · intro e he
      have := h.2.2.2.1 e.castSucc (by simpa using he)
      simpa using this
    · intro e he
      have := h.2.2.2.2 e.castSucc (by simpa using he)
      simpa using this
  · rintro ⟨hv, hp, hs, ht⟩
    refine ⟨hv, hc, hp, ?_, ?_⟩
    · intro e
      refine Fin.lastCases ?_ (fun j => ?_) e
      · intro _; exact Fin.le_of_lt d.castSucc_lt_last
      · intro h; simpa using hs j (by simpa using h)
    · intro e
      refine Fin.lastCases ?_ (fun j => ?_) e
      · intro h
        refine ⟨d.castSucc_lt_last, ?_⟩
        have hp₁ : p = a.1 := by simpa using h.symm
        have hd := hc' d (by simp [moveDisk, hp₁])
        simpa [moveDisk] using hd
      · intro h; simpa using ht j (by simpa using h)

lemma aux_D2_move_valid {n : ℕ} (s : State n) (d : Disk n) (p : Peg)
    (h : CanMove s d p) : Valid (moveDisk s d p) := by
  intro e g heg
  by_cases he : e = d <;> by_cases hg : g = d
  · subst e; subst g; rfl
  · subst e
    have hp : (s g).1 = p := by simpa [moveDisk, hg] using heg.symm
    simpa [moveDisk, hg] using (h.2.2.2 g hp).2
  · subst g
    have hp : (s e).1 = p := by simpa [moveDisk, he] using heg
    simpa [moveDisk, he] using (h.2.2.2 e hp).2.symm
  · have hh := h.1 e g (by simpa [moveDisk, he, hg] using heg)
    simpa [moveDisk, he, hg] using hh

theorem attach_move_iff {m : ℕ} (f : Mask) (a : Tower)
    (ha : TowerAllowed f a) (s t : State m) :
    RestrictedMove f (attach a s) (attach a t) ↔ RestrictedMove (pin f a) s t := by
  constructor
  · rintro ⟨⟨d, p, hm, ht⟩, hs, htres⟩
    have hcs := (aux_D2_valid a s).mp hm.1 |>.2
    have hct : ∀ e, (t e).1 = a.1 → (t e).2 = a.2 :=
      (aux_D2_valid a t).mp (ht ▸ aux_D2_move_valid (attach a s) d p hm) |>.2
    have hne : d ≠ Fin.last m := by
      intro hd
      subst d
      have hh := congrFun ht (Fin.last m)
      have hc : a.2 = a.2 + 1 := by
        have := congrArg Prod.snd hh
        simpa [moveDisk, attach] using this
      obtain ⟨ap, ac⟩ := a
      fin_cases ac <;> norm_num at hc
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
    have heq : t = moveDisk s j p := by
      have := ht.trans (aux_D2_update a s j p)
      funext i
      simpa [attach] using congrFun this i.castSucc
    have hs' : Respects (pin f a) s :=
      (aux_D2_respects f a ha s).mpr ⟨hs, hcs⟩
    have ht' : Respects (pin f a) t :=
      (aux_D2_respects f a ha t).mpr ⟨htres, hct⟩
    refine ⟨⟨j, p, ?_, heq⟩, hs', ht'⟩
    apply (aux_D2_canmove a s j p hcs ?_).mp hm
    simpa [← heq] using hct
  · rintro ⟨⟨d, p, hm, rfl⟩, hs, ht⟩
    have hs' := (aux_D2_respects f a ha s).mp hs
    have ht' := (aux_D2_respects f a ha (moveDisk s d p)).mp ht
    refine ⟨⟨d.castSucc, p, ?_, (aux_D2_update a s d p).symm⟩, hs'.1, ?_⟩
    · exact (aux_D2_canmove a s d p hs'.2 ht'.2).mpr hm
    · exact ht'.1

lemma aux_D2_reconstruct {m : ℕ} (a : Tower) (u : State (m + 1))
    (h : u (Fin.last m) = a) : attach a (fun d => u d.castSucc) = u := by
  funext d
  refine Fin.lastCases ?_ (fun j => ?_) d
  · simpa [attach] using h.symm
  · simp [attach]

theorem pinned_path_iff {m k : ℕ} (f : Mask) (a : Tower)
    (ha : TowerAllowed f a) (s t : State m) :
    PathOfLength
      (fun u v => RestrictedMove f u v ∧
        u (Fin.last m) = a ∧ v (Fin.last m) = a)
      k (attach a s) (attach a t) ↔
    PathOfLength (RestrictedMove (pin f a)) k s t := by
  induction k generalizing s with
  | zero =>
    simp only [PathOfLength]
    constructor
    · intro h
      funext d
      simpa [attach] using congrFun h d.castSucc
    · intro h; subst t; rfl
  | succ k ih =>
    simp only [PathOfLength]
    constructor
    · rintro ⟨u, ⟨hu, _, hulast⟩, hp⟩
      let v : State m := fun d => u d.castSucc
      have heq : attach a v = u := aux_D2_reconstruct a u hulast
      refine ⟨v, ?_, ?_⟩
      · apply (attach_move_iff f a ha s v).mp
        simpa only [heq] using hu
      · exact (ih v).mp (heq ▸ hp)
    · rintro ⟨u, hu, hp⟩
      refine ⟨attach a u, ⟨(attach_move_iff f a ha s u).mpr hu, ?_, ?_⟩, (ih u).mpr hp⟩ <;>
        simp [attach]

end CyclicHanoi
