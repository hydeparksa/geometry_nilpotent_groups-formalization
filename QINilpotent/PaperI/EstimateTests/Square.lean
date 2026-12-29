module

public import QINilpotent.PaperI.EstimateTests.Algebra
public import QINilpotent.PaperI.ListSquare.Algebra

/-! Specialisations to the two classes of majorants in eq:high. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open MeasureTheory


open Scaling

variable {Ω : Type*} [MeasurableSpace Ω]

theorem squareCosts (μ : Measure Ω) : Costs (Square μ) :=
  ⟨Square.zero,Square.add,Square.scale⟩

theorem boundedCosts (μ : Measure Ω) : Costs (BoundedSeq μ) :=
  ⟨BoundedSeq.zero,BoundedSeq.add,BoundedSeq.scale⟩

end QINilpotent.PaperI.Estimates
