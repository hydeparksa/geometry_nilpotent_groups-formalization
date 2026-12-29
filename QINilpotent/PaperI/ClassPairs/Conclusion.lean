module

public import QINilpotent.PaperI.ClassPairs.Spanning
public import QINilpotent.PaperI.LiftGraph.Central

/-! The three assertions in th:class from pr:pair, the two stable inclusions and fourth-component detection. -/
@[expose] public section
namespace QINilpotent.PaperI.Discrepancy
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure
open LieSubmodule

variable {H U : Type*} [LieRing H] [LieAlgebra ℝ H] [AddCommGroup U] [Module ℝ U]
    {N : LieIdeal ℝ H} (V : Piece N (second N) U) (E : Submodule ℝ U)
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {A : L →ₗ[ℝ] H}
    [LieModule.IsNilpotent H H] (b : FirstMap e A N) (fixed : E ≤ fixedLayer A V)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (P : Piece (third N) (fourth N) Z)
    (comm : E ≤ (tensor V P.p).common)
variable {D : Type*} [AddCommGroup D] [Module ℝ D]
    (Q : Piece (fourth N) (fifth N) D) (van : Vanishes (tensor V Q.p) ⊤ E E)

structure ClassBound : Prop where
  span : (third N).toSubmodule ≤ brackets V E
  central : Central N
  zero : fourth N = ⊥

include b fixed comm van in
theorem Paired.bound (h : Paired V E) : ClassBound V E := by
  have hs := h.mod_fourth V E b fixed P comm
  have hz := fourth_bot V E P comm Q van hs
  rw [hz,LieSubmodule.bot_toSubmodule,sup_bot_eq] at hs
  refine ⟨hs,?_,hz⟩
  intro a z hz'
  have he := brackets_action V E b fixed P comm a z (hs hz')
  rwa [hz,LieSubmodule.mem_bot] at he

end QINilpotent.PaperI.Discrepancy
