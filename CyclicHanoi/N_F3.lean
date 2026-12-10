module

public import CyclicHanoi.Defs
public import CyclicHanoi.N_F2

@[expose] public section

namespace CyclicHanoi

lemma aux_F3_towers_complete (a : Tower) : a ∈ allTowers := by
  rcases a with ⟨p, c⟩
  simp [allTowers]

lemma aux_F3_layers_complete (v : Layer) : v ∈ allLayers := by
  rcases v with ⟨a, b⟩
  simp [allLayers, aux_F3_towers_complete]

theorem tableOne_eq : tableOne = towerDistGraphOne := by
  funext f a b
  simp only [tableOne, towerDistGraphOne]
  split
  · exact floyd_correct allTowers aux_F3_towers_complete (unitEdge f) a b
  · rfl

theorem tableNext_eq (lower : TowerMatrix) (z : ℕ) :
    tableNext lower z = reduceDist lower z := by
  funext f a b
  simp only [tableNext, reduceDist]
  split
  · exact floyd_correct allLayers aux_F3_layers_complete (reductionEdges lower z f) (a, a) (b, b)
  · rfl

end CyclicHanoi
