import Proofs.ColorGameFreshMove.GameDecision

/-! Three-color witness and strategy by Antamansid, public notes 2206173, 2206175, 2206178.
Source: https://github.com/lefttosolve2/open-math-agents/issues/244564 -/

namespace VertexColoringSearch

open OMA.S_wp_vertex_coloring_game Function

private def innerEdges : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,5),(3,6),(4,6),(5,6)]
private def forbiddenEdges : List (Nat × Nat) :=
  [(0,9),(1,9),(2,9),(3,7),(3,9),(4,9),(5,9),(6,7),(6,8)]
private def exampleGraph : SimpleGraph (Fin 10) where
  Adj x y := x ≠ y ∧ (min x.val y.val, max x.val y.val) ∈ innerEdges ++ forbiddenEdges
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, by simpa [min_comm x.val y.val, max_comm x.val y.val] using h.2⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

private instance : DecidableRel exampleGraph.Adj := by
  intro x y
  change Decidable (x ≠ y ∧ (min x.val y.val,max x.val y.val) ∈ innerEdges ++ forbiddenEdges)
  infer_instance

private def oldState : Fin 10 → Option (Fin 3) :=
  ![none,none,none,none,none,none,none,some 0,some 1,some 2]
private def colorsUp : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private def freshState : Fin 10 → Option (Fin 4) := update (Option.map colorsUp ∘ oldState) 6 (some 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem oldWin : AliceWinsFrom exampleGraph 3 .bob oldState := by
  apply (decideWin_correct exampleGraph 7 .bob oldState (by decide +kernel)).mp
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem newLoss : ¬ AliceWinsFrom exampleGraph 4 .alice freshState := by
  intro h
  have hw := (decideWin_correct exampleGraph 6 .alice freshState (by decide +kernel)).mpr h
  have hl : decideWin exampleGraph 6 .alice freshState = false := by decide +kernel
  rw [hl] at hw
  contradiction

private theorem notMultipartite : ¬ ∃ part : Fin 10 → Fin 10,
    ∀ x y, exampleGraph.Adj x y ↔ part x ≠ part y := by
  rintro ⟨part,h⟩
  have h02 : part 0 = part 2 := by
    by_contra hb
    exact (by decide : ¬exampleGraph.Adj 0 2) ((h 0 2).mpr hb)
  have h24 : part 2 = part 4 := by
    by_contra hb
    exact (by decide : ¬exampleGraph.Adj 2 4) ((h 2 4).mpr hb)
  exact (h 0 4).mp (by decide) (h02.trans h24)

private theorem lastColor : (3 : Fin 4) ∉ Set.range colorsUp := by
  rintro ⟨c,hc⟩
  have he : c.val = 3 := congrArg Fin.val hc
  omega

theorem exact_counterexample_three : ¬ OMA.R_wp_vertex_coloring_game_R1_H2_R2.H2 := by
  intro h
  exact newLoss (h 10 3 exampleGraph (by decide) notMultipartite oldState
    (by decide +kernel) (by decide +kernel) oldWin colorsUp 6 3 (by decide) lastColor
    (by decide +kernel))

end VertexColoringSearch


theorem OMA.disproof : ¬ (OMA.R_wp_vertex_coloring_game_R1_H2_R2.H2) :=
  VertexColoringSearch.exact_counterexample_three
