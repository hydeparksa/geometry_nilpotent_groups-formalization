module

public import QINilpotent.PaperI.LoopLength.Transfer
public import QINilpotent.PaperI.AreaRows.Actual
public import QINilpotent.PaperI.MarkPiece.Second

/-! The linear representatives of a second-order marking, modulo the third lower central subalgebra. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [LieRing M] [LieAlgebra ℝ M] {I : LieIdeal ℝ M} {b : L →ₗ[ℝ] M}
    {U : Type*} [AddCommGroup U] [Module ℝ U]

structure SecondMark (e : ExpChart G L) (I : LieIdeal ℝ M) (b : L →ₗ[ℝ] M) where
  ref : L →ₗ[ℝ] M
  first : ∀ x, ref x - b x ∈ second I
  ad : ∀ x y, ref (e.ad x y) - ⁅ref x,ref y⁆ ∈ third I

namespace SecondMark
variable (A : SecondMark e I b) (V : Piece I (second I) U)

theorem agree (x : L) : V.p (A.ref x) = V.p (b x) := by
  have hh := V.kill _ (A.first x)
  rwa [map_sub,sub_eq_zero] at hh

theorem inner {x : L} (hx : x ∈ FirstMap.inner b I) : A.ref x ∈ I := by
  have hh := I.add_mem (second_le I (A.first x)) (show b x ∈ I from hx)
  rwa [sub_add_cancel] at hh

theorem derived {x : L} (hx : x ∈ Scaling.derived e (FirstMap.inner b I)) :
    A.ref x ∈ second I := by
  change x ∈ (second I).toSubmodule.comap A.ref
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨y,hy,z,hz,rfl⟩
  have hh := (second I).add_mem (third_le I (A.ad y z)) (LieSubmodule.lie_mem_lie (A.inner hy) (A.inner hz))
  rw [sub_add_cancel] at hh
  exact hh

include A in
theorem derived_zero {x : L} (hx : x ∈ Scaling.derived e (FirstMap.inner b I)) :
    V.p (b x) = 0 := by
  rw [← A.agree V]
  exact V.kill _ (A.derived hx)

end SecondMark

end QINilpotent.PaperI.Loops
