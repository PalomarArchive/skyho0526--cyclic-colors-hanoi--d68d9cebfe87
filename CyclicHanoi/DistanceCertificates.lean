module

public import CyclicHanoi.Defs

@[expose] public section

namespace CyclicHanoi
namespace DistanceCertificates

/-- A cost of `0` encodes infinity, while `k + 1` encodes a finite cost of `k`.
    The paths list just the intermediate vertices of walks to the target towers. -/
structure Row where
  costs : List Nat := []
  paths : List (List Nat) := []
  deriving Inhabited

def readCost : Nat → ℕ∞
  | 0 => ⊤
  | k + 1 => k

def towerIndex (a : Tower) : Nat := 3 * a.1.val + a.2.val

def layerIndex (a : Layer) : Nat := 9 * towerIndex a.1 + towerIndex a.2

def towerAt (i : Nat) : Tower := (Fin.ofNat 3 (i / 3), Fin.ofNat 3 i)

def layerAt (i : Nat) : Layer := (towerAt (i / 9), towerAt (i % 9))

abbrev MaskSpec := Option Color × Option Color × Option Color

def maskOf (f : MaskSpec) : Mask := ![f.1, f.2.1, f.2.2]

def maskSpec (f : Mask) : MaskSpec := (f 0, f 1, f 2)

@[simp] theorem maskOf_spec (f : Mask) : maskOf (maskSpec f) = f := by
  funext p
  fin_cases p <;> rfl

def maskDigit : Option Color → Nat
  | none => 0
  | some c => c.val + 1

def maskIndex (m : MaskSpec) : Nat := 16 * maskDigit m.1 + 4 * maskDigit m.2.1 + maskDigit m.2.2

def maskOptions : List (Option Color) := [none, some 0, some 1, some 2]

private theorem maskOptions_complete (p : Option Color) : p ∈ maskOptions := by
  cases p with
  | none => simp [maskOptions]
  | some p => fin_cases p <;> simp [maskOptions]

/-- Batch the four choices of the third peg so each kernel check is small. -/
def checkMaskSuffix (check : MaskSpec → Bool) (p q : Option Color) : Bool :=
  maskOptions.all fun r => check (p, q, r)

theorem checkMaskSuffix_sound (check : MaskSpec → Bool)
    (h : ∀ p q, checkMaskSuffix check p q = true) (m : MaskSpec) : check m = true :=
  List.all_eq_true.mp (h m.1 m.2.1) m.2.2 (maskOptions_complete _)

/-- A reduction edge preserves either the largest tower or the smaller tower. -/
def layerNeighbors (u : Layer) : List Layer :=
  allTowers.map (fun b => (u.1, b)) ++ allTowers.map (fun a => (a, u.2))

private theorem towers_complete (a : Tower) : a ∈ allTowers := by
  rcases a with ⟨p, c⟩
  simp [allTowers]

private theorem layers_complete (a : Layer) : a ∈ allLayers := by
  rcases a with ⟨p, c⟩
  simp [allLayers, towers_complete]

private theorem reduction_mem_neighbors {lower : TowerMatrix} {z : Nat} {f : Mask}
    {u v : Layer} (h : reductionEdges lower z f u v ≠ ⊤) : v ∈ layerNeighbors u := by
  have hshared : v.1 = u.1 ∨ v.2 = u.2 := by
    unfold reductionEdges at h
    split at h
    · split at h
      · exact Or.inl (by assumption : u.1 = v.1).symm
      · split at h
        next hs => exact Or.inr hs.2.2.1.symm
        next => exact (h rfl).elim
    · exact (h rfl).elim
  rcases v with ⟨a, b⟩
  rcases hshared with ha | hb
  · change a = u.1 at ha
    subst a
    exact List.mem_append_left _ (List.mem_map.mpr ⟨b, towers_complete b, rfl⟩)
  · change b = u.2 at hb
    subst b
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a, towers_complete a, rfl⟩)

/-- Check `D(v) ≤ D(u) + weight` using natural numbers for the finite case. -/
def checkEdge (du dv : Nat) (weight : ℕ∞) : Bool :=
  if du = 0 || decide (weight = ⊤) then true
  else (dv != 0) && decide (dv ≤ du + weight.toNat)

private theorem checkEdge_sound {du dv : Nat} {weight : ℕ∞}
    (h : checkEdge du dv weight = true) : readCost dv ≤ readCost du + weight := by
  cases du with
  | zero => simp [readCost]
  | succ u =>
    by_cases hw : weight = ⊤
    · simp [hw]
    lift weight to ℕ using hw
    cases dv with
    | zero => simp [checkEdge] at h
    | succ v =>
      simp [checkEdge] at h
      simpa [readCost, ← Nat.cast_add] using (ENat.natCast_le_natCast.mpr (by omega : v ≤ u + weight))

def rowCost {α : Type} (index : α → Nat) (row : Row) (v : α) : Nat :=
  row.costs.getD (index v) 0

/-- Check a source potential on the graph and a realizing walk for each finite target. -/
def checkRow {α : Type} [DecidableEq α] (E : Edge α) (vertices : List α)
    (neighbors : α → List α) (index : α → Nat) (decode : Nat → α)
    (terminal : Tower → α) (row : Row) (start : α) : Bool :=
  (rowCost index row start == 1) &&
  (vertices.all fun u =>
    let du := rowCost index row u
    du == 0 || (neighbors u).all fun v => checkEdge du (rowCost index row v) (E u v)) &&
  (allTowers.all fun b =>
    let v := terminal b
    let dv := rowCost index row v
    dv == 0 || (dv == 1 && decide (start = v)) ||
      decide (pathWeight E start ((row.paths.getD (towerIndex b) []).map decode ++ [v]) =
        readCost dv))

private theorem potential_le_walk {α : Type} (E : Edge α) (D : α → ℕ∞)
    (h : ∀ u v, D v ≤ D u + E u v) (a b : α) (xs : List α) :
    D b ≤ D a + pathWeight E a (xs ++ [b]) := by
  induction xs generalizing a with
  | nil => simpa [pathWeight] using h a b
  | cons v xs ih =>
    exact (ih v).trans (by
      simp only [List.cons_append, pathWeight, ← add_assoc]
      exact add_le_add_left (h a v) _)

private theorem checkRow_sound {α : Type} [DecidableEq α] (E : Edge α) (vertices : List α)
    (neighbors : α → List α) (index : α → Nat) (decode : Nat → α)
    (terminal : Tower → α) (row : Row) (start : α)
    (complete : ∀ v, v ∈ vertices) (edges : ∀ u v, E u v ≠ ⊤ → v ∈ neighbors u)
    (h : checkRow E vertices neighbors index decode terminal row start = true) (b : Tower) :
    weightedDist E start (terminal b) = readCost (rowCost index row (terminal b)) := by
  simp only [checkRow, Bool.and_eq_true_iff, List.all_eq_true] at h
  let D := fun v => readCost (rowCost index row v)
  have hstart : D start = 0 := by
    simp [D, beq_iff_eq.mp h.1.1, readCost]
  have hrelax (u v : α) : D v ≤ D u + E u v := by
    by_cases he : E u v = ⊤
    · simp [he]
    rcases Bool.or_eq_true_iff.mp (h.1.2 u (complete u)) with hu | hu
    · have hu' : rowCost index row u = 0 := beq_iff_eq.mp hu
      simp [D, hu', readCost]
    · exact checkEdge_sound (List.all_eq_true.mp hu v (edges u v he))
  change natCost (WeightedPath E start (terminal b)) = D (terminal b)
  apply le_antisymm
  · rcases Bool.or_eq_true_iff.mp (h.2 b (towers_complete b)) with hb | hb
    · rcases Bool.or_eq_true_iff.mp hb with ht | hz
      · have ht' : rowCost index row (terminal b) = 0 := beq_iff_eq.mp ht
        simp [D, ht', readCost]
      · obtain ⟨hz, heq⟩ := Bool.and_eq_true_iff.mp hz
        have hd : D (terminal b) = 0 := by simp [D, beq_iff_eq.mp hz, readCost]
        rw [hd]
        exact sInf_le ⟨0, Or.inl ⟨of_decide_eq_true heq, rfl⟩, rfl⟩
    · have heq : pathWeight E start ((row.paths.getD (towerIndex b) []).map decode ++
          [terminal b]) = D (terminal b) := of_decide_eq_true hb
      by_cases ht : D (terminal b) = ⊤
      · rw [ht]
        exact le_top
      · rw [← ENat.natCast_toNat ht]
        exact sInf_le ⟨(D (terminal b)).toNat, Or.inr ⟨_, by simp, by
          rw [heq, ENat.natCast_toNat ht]⟩, rfl⟩
  · apply le_sInf
    rintro _ ⟨k, hk, rfl⟩
    rcases hk with ⟨heq, rfl⟩ | ⟨xs, _, hw⟩
    · rw [← heq, hstart]
      rfl
    · simpa [hstart, hw] using potential_le_walk E D hrelax start (terminal b) xs

abbrev Rows := MaskSpec → List Row

def checkGraph {α : Type} [DecidableEq α] (E : Edge α) (vertices : List α)
    (neighbors : α → List α) (index : α → Nat) (decode : Nat → α)
    (terminal : Tower → α) (m : MaskSpec) (rows : List Row) : Bool :=
  allTowers.all fun a =>
    if TowerAllowed (maskOf m) a then
      checkRow E vertices neighbors index decode terminal (rows.getD (towerIndex a) default)
        (terminal a)
    else true

def matrix {α : Type} (index : α → Nat) (terminal : Tower → α) (rows : Rows) : TowerMatrix :=
  fun f a b =>
    if TowerAllowed f a ∧ TowerAllowed f b then
      readCost (rowCost index ((rows (maskSpec f)).getD (towerIndex a) default) (terminal b))
    else ⊤

private theorem graph_sound {α : Type} [DecidableEq α] (E : Mask → Edge α) (vertices : List α)
    (neighbors : α → List α) (index : α → Nat) (decode : Nat → α)
    (terminal : Tower → α) (rows : Rows)
    (complete : ∀ v, v ∈ vertices) (edges : ∀ f u v, E f u v ≠ ⊤ → v ∈ neighbors u)
    (h : ∀ m, checkGraph (E (maskOf m)) vertices neighbors index decode terminal m (rows m) = true) :
    (fun f a b => if TowerAllowed f a ∧ TowerAllowed f b then
      weightedDist (E f) (terminal a) (terminal b) else ⊤) = matrix index terminal rows := by
  funext f a b
  by_cases hab : TowerAllowed f a ∧ TowerAllowed f b
  · have hm := List.all_eq_true.mp (h (maskSpec f)) a (towers_complete a)
    rw [maskOf_spec, ite_eq_left hab.1] at hm
    simp only [hab, matrix]
    exact checkRow_sound _ _ _ _ _ _ _ _ complete (edges f) hm b
  · simp [matrix, hab]

def checkOne (m : MaskSpec) (rows : List Row) : Bool :=
  checkGraph (unitEdge (maskOf m)) allTowers (fun _ => allTowers) towerIndex towerAt id m rows

def oneMatrix (rows : Rows) : TowerMatrix := matrix towerIndex id rows

theorem one_sound (rows : Rows) (h : ∀ m, checkOne m (rows m) = true) :
    towerDistGraphOne = oneMatrix rows :=
  graph_sound unitEdge allTowers (fun _ => allTowers) towerIndex towerAt id rows
    towers_complete (fun _ _ v _ => towers_complete v) h

theorem towerDist_one_of
    (one_disk : ∀ f a b, TowerAllowed f a → TowerAllowed f b →
      towerDist 1 f a b = weightedDist (unitEdge f) a b) :
    towerDist 1 = towerDistGraphOne := by
  funext f a b
  by_cases hab : TowerAllowed f a ∧ TowerAllowed f b
  · simpa [towerDistGraphOne, hab] using one_disk f a b hab.1 hab.2
  · simp [towerDist, towerDistGraphOne, hab]

def checkNext (lower : TowerMatrix) (z : Nat) (m : MaskSpec) (rows : List Row) : Bool :=
  checkGraph (reductionEdges lower z (maskOf m)) allLayers layerNeighbors layerIndex layerAt
    (fun a => (a, a)) m rows

def nextMatrix (rows : Rows) : TowerMatrix := matrix layerIndex (fun a => (a, a)) rows

theorem next_sound (lower : TowerMatrix) (z : Nat) (rows : Rows)
    (h : ∀ m, checkNext lower z m (rows m) = true) : reduceDist lower z = nextMatrix rows :=
  graph_sound (reductionEdges lower z) allLayers layerNeighbors layerIndex layerAt
    (fun a => (a, a)) rows layers_complete (fun _ _ _ => reduction_mem_neighbors) h

def checkMatrix (A B : TowerMatrix) (m : MaskSpec) : Bool :=
  allTowers.all fun a => allTowers.all fun b => decide (A (maskOf m) a b = B (maskOf m) a b)

theorem matrix_sound (A B : TowerMatrix) (h : ∀ m, checkMatrix A B m = true) : A = B := by
  funext f a b
  have hm := (List.all_eq_true.mp (List.all_eq_true.mp (h (maskSpec f)) a (towers_complete a)))
    b (towers_complete b)
  simpa only [maskOf_spec] using of_decide_eq_true hm

end DistanceCertificates
end CyclicHanoi
