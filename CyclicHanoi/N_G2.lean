module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_X1

@[expose] public section

namespace CyclicHanoi

theorem model_expected (m : ℕ) (src dst : Peg) (h : src ≠ dst) (j : Color) :
    ∃ k : ℕ, modelMatrix (sequenceParams m) freeMask (src, 0) (dst, j) = (k : ℕ∞) ∧
      (k : ℝ) = expectedCost (m + 3) j := by
  have hrec : ∀ n, xNat (n + 2) = 2 * (xNat (n + 1) + xNat n) := by
    intro n
    rfl
  have hpos : 1 ≤ 6 * xNat (m + 2) + 4 * xNat (m + 1) := by
    rw [hrec m]
    have hp : 1 ≤ xNat (m + 1) := by
      induction m with
      | zero => simp [xNat]
      | succ m ih => rw [hrec]; omega
    omega
  have hf : List.filterMap freeMask (List.finRange 3) = [] := by decide
  have hn : m + 3 ≠ 1 := by omega
  fin_cases j
  · refine ⟨5 * xNat (m + 2) + 4 * xNat (m + 1) + 1, ?_, ?_⟩
    · simp [modelMatrix, modelLabel, TowerAllowed, freeMask, freeLabel, h, hf, labelValue, sequenceParams]
    · simp [expectedCost, hn]
      rw [← xNat_eq_x, ← xNat_eq_x]
      have hr := congrArg (fun n : ℕ => (n : ℝ)) (hrec (m + 1))
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
      linarith
  · refine ⟨6 * xNat (m + 2) + 4 * xNat (m + 1) - 1, ?_, ?_⟩
    · simp [modelMatrix, modelLabel, TowerAllowed, freeMask, freeLabel, h, hf, labelValue, sequenceParams]
    · simp [expectedCost]
      rw [← xNat_eq_x]
      rw [Nat.cast_sub hpos]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hr₁ := congrArg (fun n : ℕ => (n : ℝ)) (hrec (m + 1))
      have hr₂ := congrArg (fun n : ℕ => (n : ℝ)) (hrec (m + 2))
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr₁ hr₂
      linarith
  · refine ⟨4 * xNat (m + 2) + 4 * xNat (m + 1) + 3, ?_, ?_⟩
    · simp [modelMatrix, modelLabel, TowerAllowed, freeMask, freeLabel, h, hf, labelValue, sequenceParams]
    · simp [expectedCost, hn]
      rw [← xNat_eq_x]
      have hr := congrArg (fun n : ℕ => (n : ℝ)) (hrec (m + 1))
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
      linarith

end CyclicHanoi
