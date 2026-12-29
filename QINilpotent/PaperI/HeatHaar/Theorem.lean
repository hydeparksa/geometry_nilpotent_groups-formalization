module

public import QINilpotent.PaperI.HeatHaar.Normalise
public import QINilpotent.PaperI.TraceHeat.Input

/-! The registered input in Paper I reduces to the precise normalisation of Fischer and Ruzhansky. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped NNReal ContDiff SchwartzMap
open Operator

namespace Heat
universe v w

/-- Exactly the same input suffices if the groups are non-trivial, Haar
measure assigns mass one to the parallelepiped in the chosen homogeneous
basis, and unitary representations are tested in the smallest universe. -/
theorem input_iff : Input.{v,w} ↔
    ∀ {V ι : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
      {c : ℕ} (F : Geometry.Free.Model V c) (b : Basis ι ℝ V)
      [MeasurableSpace F.L] [BorelSpace F.L] (A : GradedScale F.e), Nontrivial F.L →
        FischerRuzhansky.{0} A A.basis.addHaar F.H.central (F.i ∘ b) := by
  constructor
  · intro h V ι _ _ _ c F b _ _ A _
    exact (h F b A.basis.addHaar A).change
  intro h V ι _ _ _ c F b _ _ ν _ A
  exact normalised F.H (fun n => (h F b A n).change)

end Heat

end QINilpotent.PaperI.Estimates
