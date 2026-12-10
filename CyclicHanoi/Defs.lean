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

abbrev Mask := Peg → Option Color
abbrev Tower := Peg × Color
abbrev Layer := Tower × Tower
abbrev Edge (α : Type*) := α → α → ℕ∞
abbrev TowerMatrix := Mask → Edge Tower

def freeMask : Mask := fun _ => none

def TowerAllowed (f : Mask) (a : Tower) : Prop :=
  f a.1 = none ∨ f a.1 = some a.2

instance (f : Mask) (a : Tower) : Decidable (TowerAllowed f a) := by
  unfold TowerAllowed
  infer_instance

def pin (f : Mask) (a : Tower) : Mask :=
  Function.update f a.1 (some a.2)

def Respects {n : ℕ} (f : Mask) (s : State n) : Prop :=
  ∀ d, TowerAllowed f (s d)

def RestrictedMove {n : ℕ} (f : Mask) (s t : State n) : Prop :=
  Move s t ∧ Respects f s ∧ Respects f t

def attach {m : ℕ} (a : Tower) (s : State m) : State (m + 1) :=
  Fin.lastCases a s

def layerState (m : ℕ) (v : Layer) : State (m + 1) :=
  attach v.1 (tower m v.2.1 v.2.2)

def LayerAllowed (f : Mask) (v : Layer) : Prop :=
  TowerAllowed f v.1 ∧ TowerAllowed (pin f v.1) v.2

instance (f : Mask) (v : Layer) : Decidable (LayerAllowed f v) := by
  unfold LayerAllowed
  infer_instance

def BigStep (f : Mask) (v w : Layer) : Prop :=
  LayerAllowed f v ∧ LayerAllowed f w ∧ v.2 = w.2 ∧
    v.1.1 ≠ w.1.1 ∧ v.1.1 ≠ v.2.1 ∧ w.1.1 ≠ v.2.1 ∧ w.1.2 = v.1.2 + 1

instance (f : Mask) (v w : Layer) : Decidable (BigStep f v w) := by
  unfold BigStep
  infer_instance

noncomputable def natCost (P : ℕ → Prop) : ℕ∞ :=
  sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | P k})

noncomputable def towerDist (n : ℕ) : TowerMatrix :=
  fun f a b =>
    if TowerAllowed f a ∧ TowerAllowed f b then
      natCost (fun k => PathOfLength (RestrictedMove f) k
        (tower n a.1 a.2) (tower n b.1 b.2))
    else ⊤

/-- The list records each successive vertex, including the final vertex of a nonempty walk. -/
def pathWeight {α : Type*} (E : Edge α) (a : α) : List α → ℕ∞
  | [] => 0
  | b :: tail => E a b + pathWeight E b tail

def WeightedPathWithin {α : Type*} (E : Edge α) (S : Set α) (a b : α) (k : ℕ) : Prop :=
  (a = b ∧ k = 0) ∨
    ∃ middle : List α, (∀ c ∈ middle, c ∈ S) ∧ pathWeight E a (middle ++ [b]) = (k : ℕ∞)

abbrev WeightedPath {α : Type*} (E : Edge α) : α → α → ℕ → Prop :=
  WeightedPathWithin E Set.univ

noncomputable def weightedDistWithin {α : Type*} (E : Edge α) (S : Set α) (a b : α) : ℕ∞ :=
  natCost (WeightedPathWithin E S a b)

noncomputable def weightedDist {α : Type*} (E : Edge α) (a b : α) : ℕ∞ :=
  weightedDistWithin E Set.univ a b

def unitEdge (f : Mask) : Edge Tower :=
  fun a b =>
    if TowerAllowed f a ∧ TowerAllowed f b ∧ a.1 ≠ b.1 ∧ b.2 = a.2 + 1 then 1 else ⊤

noncomputable def towerDistGraphOne : TowerMatrix :=
  fun f a b =>
    if TowerAllowed f a ∧ TowerAllowed f b then weightedDist (unitEdge f) a b else ⊤

def reductionEdges (lower : TowerMatrix) (z : ℕ) (f : Mask) : Edge Layer :=
  fun v w =>
    if LayerAllowed f v ∧ LayerAllowed f w ∧ v ≠ w then
      if v.1 = w.1 then lower (pin f v.1) v.2 w.2
      else if BigStep f v w then (z : ℕ∞) else ⊤
    else ⊤

noncomputable def reduceDist (lower : TowerMatrix) (z : ℕ) : TowerMatrix :=
  fun f a b =>
    if TowerAllowed f a ∧ TowerAllowed f b then
      weightedDist (reductionEdges lower z f) (a, a) (b, b)
    else ⊤

def allTowers : List Tower :=
  (List.finRange 3).flatMap fun p => (List.finRange 3).map fun c => (p, c)

def allLayers : List Layer :=
  allTowers.flatMap fun a => allTowers.map fun b => (a, b)

abbrev DistanceTable (n : ℕ) := Vector (Vector ℕ∞ n) n

def distanceEntry {n : ℕ} (table : DistanceTable n) (i j : Fin n) : ℕ∞ :=
  table[i.val][j.val]

def minDistance (a b : ℕ∞) : ℕ∞ :=
  if a = ⊤ then b else if b = ⊤ then a else (min a.toNat b.toNat : ℕ)

/-- Each pivot uses the unchanged matrix from the preceding iteration. -/
def floydTable {α : Type*} [DecidableEq α] (vs : List α) (E : Edge α) :
    DistanceTable vs.length :=
  let initial : DistanceTable vs.length :=
    Vector.ofFn fun i => Vector.ofFn fun j =>
      if vs[i.val] = vs[j.val] then 0 else E vs[i.val] vs[j.val]
  (List.finRange vs.length).foldl (fun table k =>
    Vector.ofFn fun i => Vector.ofFn fun j =>
      minDistance (distanceEntry table i j) (distanceEntry table i k + distanceEntry table k j))
    initial

def floydEntry {α : Type*} [DecidableEq α] (vs : List α)
    (table : DistanceTable vs.length) (a b : α) : ℕ∞ :=
  if hi : vs.idxOf a < vs.length then
    if hj : vs.idxOf b < vs.length then
      distanceEntry table ⟨vs.idxOf a, hi⟩ ⟨vs.idxOf b, hj⟩
    else ⊤
  else ⊤

def floydDist {α : Type*} [DecidableEq α] (vs : List α) (E : Edge α) : Edge α :=
  floydEntry vs (floydTable vs E)

def tableOne : TowerMatrix :=
  fun f =>
    let table := floydTable allTowers (unitEdge f)
    fun a b =>
      if TowerAllowed f a ∧ TowerAllowed f b then floydEntry allTowers table a b else ⊤

def tableNext (lower : TowerMatrix) (z : ℕ) : TowerMatrix :=
  fun f =>
    let table := floydTable allLayers (reductionEdges lower z f)
    fun a b =>
      if TowerAllowed f a ∧ TowerAllowed f b then
        floydEntry allLayers table (a, a) (b, b)
      else ⊤

/-- The small cases use this table at n = 1 and n = 2. -/
def smallMoves (n : ℕ) (j : Color) : ℕ :=
  if n = 1 then
    if j = 0 then 3 else if j = 1 then 1 else 2
  else
    if j = 0 then 6 else if j = 1 then 5 else 7

inductive CostLabel
  | zero | unreachable | A | B | H | I | J | K
  deriving DecidableEq

def freeLabel (a b : Tower) : CostLabel :=
  let δ := b.2 - a.2
  if a.1 = b.1 then
    if δ = 0 then .zero else if δ = 1 then .H else .I
  else
    if δ = 0 then .J else if δ = 1 then .A else .K

def pinnedLabel (a b : Tower) : CostLabel :=
  let δ := b.2 - a.2
  if δ = 1 then .A else if δ = 2 then .B else .unreachable

def modelLabel (f : Mask) (a b : Tower) : CostLabel :=
  if ¬ (TowerAllowed f a ∧ TowerAllowed f b) then .unreachable
  else if a = b then .zero
  else
    let colors := (List.finRange 3).filterMap f
    match colors with
    | [] => freeLabel a b
    | [c] =>
      if (f a.1 = none ∧ a.2 = c) ∨ (f b.1 = none ∧ b.2 = c) then .unreachable
      else if f a.1 = none ∧ f b.1 = none then freeLabel a b
      else pinnedLabel a b
    | [c, d] =>
      if c = d ∨ (f a.1 = none ∧ a.2 ∈ colors) ∨ (f b.1 = none ∧ b.2 ∈ colors) then
        .unreachable
      else pinnedLabel a b
    | [c, d, e] =>
      if c = d ∨ c = e ∨ d = e then .unreachable else pinnedLabel a b
    | _ => .unreachable

structure Parameters where
  u : ℕ
  v : ℕ
  z : ℕ

def labelValue (w : Parameters) : CostLabel → ℕ∞
  | .zero => 0
  | .unreachable => ⊤
  | .A => ((6 * w.u + 4 * w.v - w.z : ℕ) : ℕ∞)
  | .B => ((8 * w.u + 6 * w.v - w.z : ℕ) : ℕ∞)
  | .H => ((6 * w.u + 4 * w.v + 2 * w.z : ℕ) : ℕ∞)
  | .I => ((4 * w.u + 4 * w.v : ℕ) : ℕ∞)
  | .J => ((5 * w.u + 4 * w.v + w.z : ℕ) : ℕ∞)
  | .K => ((4 * w.u + 4 * w.v + 3 * w.z : ℕ) : ℕ∞)

def modelMatrix (w : Parameters) : TowerMatrix :=
  fun f a b => labelValue w (modelLabel f a b)

def paramStep (w : Parameters) : Parameters :=
  ⟨2 * (w.u + w.v), w.u, w.z⟩

def rays (i : Fin 3) : Parameters :=
  if i = 0 then ⟨2, 1, 1⟩ else if i = 1 then ⟨2, 1, 0⟩ else ⟨4, 1, 0⟩

def sumThree (a : Fin 3 → ℕ) : ℕ := a 0 + a 1 + a 2

def combineParams (coeffs : Fin 3 → ℕ) : Parameters :=
  ⟨sumThree fun i => coeffs i * (rays i).u,
   sumThree fun i => coeffs i * (rays i).v,
   sumThree fun i => coeffs i * (rays i).z⟩

def raySum : Parameters := combineParams (fun _ => 1)

/-- The blend is used when all three inputs have the same finite support. -/
def blendValue (c : Fin 3 → ℕ∞) (coeffs : Fin 3 → ℕ) : ℕ∞ :=
  if c 0 = ⊤ then ⊤ else (sumThree (fun i => coeffs i * (c i).toNat) : ℕ∞)

def blendEdges {α : Type*} (E : Fin 3 → Edge α) (coeffs : Fin 3 → ℕ) : Edge α :=
  fun a b => blendValue (fun i => E i a b) coeffs

def xNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * (xNat (k + 1) + xNat k)

/-- The index m represents the game with m + 3 disks. -/
def sequenceParams (m : ℕ) : Parameters :=
  ⟨xNat (m + 2), xNat (m + 1), 1⟩

end CyclicHanoi
