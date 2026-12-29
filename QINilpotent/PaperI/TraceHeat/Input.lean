module

public import QINilpotent.PaperI.EstimatePotential.Time

/-! The heat-kernel input on free lists, with the hypotheses of Fischer and Ruzhansky
checked separately at each application of the time-letter theorem. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module

namespace Heat
universe v w

def Input : Prop :=
  ∀ {V ι : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {c : ℕ} (F : Geometry.Free.Model V c) (b : Basis ι ℝ V)
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]
    (A : GradedScale F.e), FischerRuzhansky.{w} A ν F.H.central (F.i ∘ b)

end Heat

end QINilpotent.PaperI.Estimates
