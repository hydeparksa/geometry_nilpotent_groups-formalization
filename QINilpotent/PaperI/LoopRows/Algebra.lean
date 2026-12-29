module

public import QINilpotent.PaperI.LoopRows.Fields

/-! The coefficient of each unmarked second increment is the corresponding incoming first coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]

theorem Coordinates.increment (b : Coordinates T ι) (c y v : U) (l : ι → ℝ) :
    (∑ i, b.r i (c+y) * l i) + T.T (c+y) (c+y) v / 3 -
      ((∑ i, b.r i y * l i) + T.T y y v / 3) =
    primitiveVelocity T c y v +
      ∑ i, b.r i c * (l i + T.T (b.e i) y ((1/2 : ℝ) • v)) := by
  have he := primitive_identity T c y v
  rw [b.first c] at he
  simp only [map_add,add_mul,mul_add,Finset.sum_add_distrib] at he ⊢
  linarith

end QINilpotent.PaperI.Loops
