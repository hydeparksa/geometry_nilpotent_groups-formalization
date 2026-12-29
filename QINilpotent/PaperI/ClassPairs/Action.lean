module

public import QINilpotent.PaperI.ClassPairs.Nilpotence

/-! The ambient action on the stable lifts and on the span of their actual brackets. -/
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

include b fixed in
theorem lift_action (a : H) (x : U) (hx : x ∈ E) : ⁅a,V.s x⁆ ∈ second N := by
  obtain ⟨X,hX⟩ := b.onto a
  have he : V.act A X x = 0 :=
    (fixed.trans (iInf_le (fun Y => LinearMap.ker (V.act A Y)) X)) hx
  have hm := (V.zero _ (N.lie_mem (V.mem x))).mp (show V.p ⁅A X,V.s x⁆ = 0 from he)
  have hh := (second N).lie_mem (x := V.s x) hX
  rw [← lie_skew,sub_lie] at hh
  have hf := (second N).sub_mem hm hh
  rwa [neg_sub,sub_sub_cancel] at hf

omit [LieModule.IsNilpotent H H] in
include comm in
theorem lift_second (x : U) (hx : x ∈ E) {w : H} (hw : w ∈ second N) :
    ⁅V.s x,w⁆ ∈ fourth N := by
  apply common_outside V (Piece.standard (third_le N)) P (V.mem x) _ hw
  rw [V.inv]
  exact comm hx

include b fixed comm in
theorem brackets_action (a : H) : ∀ z ∈ brackets V E, ⁅a,z⁆ ∈ fourth N := by
  suffices hh : brackets V E ≤ (fourth N).toSubmodule.comap (bracket H a) from fun _ hz => hh hz
  rw [brackets,Submodule.span_le]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change ⁅a,⁅V.s x,V.s y⁆⁆ ∈ fourth N
  rw [leibniz_lie,← lie_skew ⁅a,V.s x⁆]
  exact (fourth N).add_mem
    ((fourth N).neg_mem (lift_second V E P comm y hy (lift_action V E b fixed a x hx)))
    (lift_second V E P comm x hx (lift_action V E b fixed a y hy))

end QINilpotent.PaperI.Discrepancy
