module

public import QINilpotent.PaperI.BoxCubic.Obstruction

/-! The contact system for the first variation has two extra equations, the choice of complement and invariance of the top output on half-weight lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M]
    {F : Components V Z M} {X : V → End ℂ M}

structure BoxSystem (F : Components V Z M) (X : V → End ℂ M) : Prop where
  contact : F.solves f.leading X
  projected : ∀ p : Dual ℝ V, F.u (p - p.comp (clean f)) = 0
  half : ∀ k ∈ f.layer (1/2), ∀ p : Dual ℝ V, X k (F.u (p.comp (piece f 1))) = 0

end QINilpotent.PaperI.Geometry
