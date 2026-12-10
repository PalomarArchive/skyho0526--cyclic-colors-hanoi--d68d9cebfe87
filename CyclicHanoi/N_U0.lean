module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi

lemma aux_U0_path (n k : ℕ) (s t : State n) :
    PathOfLength (RestrictedMove freeMask) k s t ↔ PathOfLength Move k s t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    simp [PathOfLength, RestrictedMove, Respects, TowerAllowed, freeMask, ih]

theorem unrestricted_cost (n : ℕ) (src dst : Peg) (j : Color) :
    towerDist n freeMask (src, 0) (dst, j) =
      optimalCost (tower n src 0) (tower n dst j) := by
  simp [towerDist, TowerAllowed, freeMask, natCost, optimalCost, aux_U0_path]

end CyclicHanoi
