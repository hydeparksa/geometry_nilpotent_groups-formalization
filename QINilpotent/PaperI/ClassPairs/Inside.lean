module

public import QINilpotent.PaperI.ClassPairs.Action

/-! Fourth-component detection for fixed lifts extends to every element of the attained ideal. -/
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

omit [LieModule.IsNilpotent H H] in
include comm van in
theorem brackets_inside {a : H} (ha : a ∈ N) : ∀ z ∈ brackets V E, ⁅a,z⁆ ∈ fifth N := by
  suffices hh : brackets V E ≤ (fifth N).toSubmodule.comap (bracket H a) from fun _ hz => hh hz
  rw [brackets,Submodule.span_le]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  let W := Piece.standard (third_le N)
  have he : V.p (V.s x) ∈ (tensor V P.p).common := by rw [V.inv]; exact comm hx
  have hm := common_pair V W P (V.mem x) he (V.mem y) (V.mem (V.p a))
  have hv := (Q.zero _ hm).mp (van (V.p a) Submodule.mem_top x hx y hy)
  have hw := common_four V W P (V.mem x) he (V.mem y) (V.diff a ha)
  rw [← lie_skew,sub_lie,neg_sub] at hw
  change ⁅a,⁅V.s x,V.s y⁆⁆ ∈ fifth N
  have hh := (fifth N).add_mem hw hv
  rwa [sub_add_cancel] at hh

end QINilpotent.PaperI.Discrepancy
