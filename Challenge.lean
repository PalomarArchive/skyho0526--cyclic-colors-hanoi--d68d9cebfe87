module

public import Mathlib

@[expose] public section

/-! The unrestricted conjecture in *Cyclic-Colors Tower of Hanoi* (2612.09902, item p2). -/

namespace CyclicHanoi

abbrev Peg := Fin 3
abbrev Color := Fin 3
abbrev Disk (n : ℕ) := Fin n
abbrev State (n : ℕ) := Disk n → Peg × Color

def tower (n : ℕ) (p : Peg) (c : Color) : State n :=
  fun _ => (p, c)

/-- The size order fixes each stack. Its disks must all have the same color. -/
def Valid {n : ℕ} (s : State n) : Prop :=
  ∀ d e, (s d).1 = (s e).1 → (s d).2 = (s e).2

def moveDisk {n : ℕ} (s : State n) (d : Disk n) (p : Peg) : State n :=
  Function.update s d (p, (s d).2 + 1)

/-- Check the source top and the size and new color on the destination stack. -/
def CanMove {n : ℕ} (s : State n) (d : Disk n) (p : Peg) : Prop :=
  Valid s ∧ p ≠ (s d).1 ∧
    (∀ e, (s e).1 = (s d).1 → d ≤ e) ∧
    (∀ e, (s e).1 = p → d < e ∧ (s d).2 + 1 = (s e).2)

def Move {n : ℕ} (s t : State n) : Prop :=
  ∃ (d : Disk n) (p : Peg), CanMove s d p ∧ t = moveDisk s d p

/-- Exactly the given number of steps, counting transitions rather than states. -/
def PathOfLength {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ u, R s u ∧ PathOfLength R k u t

/-- The infimum is a minimum whenever a path exists, and is top otherwise. -/
noncomputable def optimalCost {n : ℕ} (s t : State n) : ℕ∞ :=
  sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | PathOfLength Move k s t})

noncomputable def x (k : ℕ) : ℝ :=
  ((1 + Real.sqrt 3) ^ k - (1 - Real.sqrt 3) ^ k) / (2 * Real.sqrt 3)

noncomputable def expectedCost (n : ℕ) (j : Color) : ℝ :=
  if j = 1 then x (n + 1) - 1
  else if n = 1 then
    if j = 0 then 3 else 2
  else if j = 0 then 2 * x n + x (n - 1) + 1
  else 2 * x n + 3

/-- the exact minimum move counts of the cyclic-colors Tower of Hanoi (a conjecture of Breuer and Gonen). See the module docstring and `README.md` for the informal account. -/
theorem cyclic_hanoi_optimal_cost (n : ℕ) (hn : 1 ≤ n) (src dst : Peg) (h : src ≠ dst) (j : Color) :
    ∃ k : ℕ, optimalCost (tower n src 0) (tower n dst j) = (k : ℕ∞) ∧
      (k : ℝ) = expectedCost n j := by
  sorry

end CyclicHanoi
