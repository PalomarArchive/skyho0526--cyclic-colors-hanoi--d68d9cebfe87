module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi

lemma aux_D3_last {m : ℕ} (a : Tower) (s : State m) : attach a s (Fin.last m) = a := by
  simp [attach]

lemma aux_D3_small {m : ℕ} (a : Tower) (s : State m) (i : Fin m) :
    attach a s i.castSucc = s i := by
  simp [attach]

lemma aux_D3_third (x y z w : Peg) (hxy : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) : z = w := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp_all

theorem largest_step_iff {m : ℕ} (hm : 1 ≤ m) (f : Mask)
    (a b : Tower) (hab : a ≠ b) (s t : State m) :
    RestrictedMove f (attach a s) (attach b t) ↔
      ∃ c : Tower, s = tower m c.1 c.2 ∧ t = s ∧ BigStep f (a, c) (b, c) := by
  constructor
  · rintro ⟨⟨d, p, hc, he⟩, hs, ht⟩
    have hd : d = Fin.last m := by
      by_contra hn
      have hh := congrFun he (Fin.last m)
      simp [aux_D3_last, moveDisk, Function.update_of_ne (Ne.symm hn)] at hh
      exact hab hh.symm
    subst d
    have hp : p = b.1 := by
      have hh := congrFun he (Fin.last m)
      simpa [aux_D3_last, moveDisk] using congrArg Prod.fst hh.symm
    subst p
    have hcol : b.2 = a.2 + 1 := by
      have hh := congrFun he (Fin.last m)
      simpa [aux_D3_last, moveDisk] using congrArg Prod.snd hh
    have hts : t = s := by
      funext i
      have hh := congrFun he i.castSucc
      simpa [aux_D3_small, moveDisk, Function.update_of_ne (Fin.castSucc_ne_last i)] using hh
    let i : Fin m := ⟨0, hm⟩
    let c : Tower := s i
    have hsrc (j : Fin m) : (s j).1 ≠ a.1 := by
      intro hj
      have h := hc.2.2.1 j.castSucc
      simp only [aux_D3_small, aux_D3_last] at h
      exact (not_le_of_gt (Fin.castSucc_lt_last j)) (h hj)
    have hdst (j : Fin m) : (s j).1 ≠ b.1 := by
      intro hj
      have h := hc.2.2.2 j.castSucc
      simp only [aux_D3_small, aux_D3_last] at h
      exact (not_lt_of_ge (Fin.le_last j.castSucc)) (h hj).1
    have habp : a.1 ≠ b.1 := by simpa [aux_D3_last] using hc.2.1.symm
    have hpeg (j : Fin m) : (s j).1 = c.1 :=
      aux_D3_third a.1 b.1 (s j).1 c.1 (by simpa [aux_D3_last] using hc.2.1.symm) (hsrc j) (hdst j) (hsrc i) (hdst i)
    have hst : s = tower m c.1 c.2 := by
      funext j
      have hcolor := hc.1 j.castSucc i.castSucc
      simp only [aux_D3_small] at hcolor
      have hh := hcolor (hpeg j)
      exact Prod.ext (hpeg j) hh
    have ha : TowerAllowed f a := by simpa [aux_D3_last] using hs (Fin.last m)
    have hb : TowerAllowed f b := by simpa [aux_D3_last] using ht (Fin.last m)
    have hcf : TowerAllowed f c := by simpa [c, aux_D3_small] using hs i.castSucc
    have hca : c.1 ≠ a.1 := hsrc i
    have hcb : c.1 ≠ b.1 := hdst i
    have hpin_a : TowerAllowed (pin f a) c := by
      simpa [TowerAllowed, pin, Function.update_of_ne hca] using hcf
    have hpin_b : TowerAllowed (pin f b) c := by
      simpa [TowerAllowed, pin, Function.update_of_ne hcb] using hcf
    exact ⟨c, hst, hts, ⟨⟨ha, hpin_a⟩, ⟨hb, hpin_b⟩, rfl,
      (by simpa [aux_D3_last] using hc.2.1.symm), (hsrc i).symm, (hdst i).symm, hcol⟩⟩
  · rintro ⟨c, rfl, rfl, h⟩
    rcases h with ⟨⟨ha, hca⟩, ⟨hb, hcb⟩, _, habp, hac, hbc, hcol⟩
    have hc : TowerAllowed f c := by
      simpa [TowerAllowed, pin, Function.update_of_ne hac.symm] using hca
    have hv : Valid (attach a (tower m c.1 c.2)) := by
      intro d e
      induction d using Fin.lastCases with
      | last =>
        induction e using Fin.lastCases with
        | last => simp [aux_D3_last]
        | cast i => simp [aux_D3_last, aux_D3_small, tower, hac]
      | cast i =>
        induction e using Fin.lastCases with
        | last => simp [aux_D3_last, aux_D3_small, tower, Ne.symm hac]
        | cast j => simp [aux_D3_small, tower]
    refine ⟨⟨Fin.last m, b.1, ⟨hv, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · simpa [aux_D3_last] using habp.symm
    · intro e
      induction e using Fin.lastCases with
      | last => simp
      | cast i => simp [aux_D3_last, aux_D3_small, tower, Ne.symm hac]
    · intro e
      induction e using Fin.lastCases with
      | last => simp [aux_D3_last, habp]
      | cast i => simp [aux_D3_small, tower, Ne.symm hbc]
    · funext d
      refine Fin.lastCases ?_ (fun i => ?_) d
      · simp [moveDisk, aux_D3_last]
        exact Prod.ext rfl hcol
      · simp [moveDisk, aux_D3_small]
    · intro d
      exact Fin.lastCases (by simpa [aux_D3_last] using ha)
        (fun i => by simpa [aux_D3_small, tower] using hc) d
    · intro d
      exact Fin.lastCases (by simpa [aux_D3_last] using hb)
        (fun i => by simpa [aux_D3_small, tower] using hc) d

end CyclicHanoi
