module

public import QINilpotent.PaperI.HessianList.Equations

/-! The coefficient of a first increment includes the full second marking of the letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
variable {Ω : Type*}

noncomputable def coefficients (Y : M) (Z : Ω → M) : Coefficients Ω U where
  i := V.p Y
  v ω := delta V Y (Z ω)
  lower i ω := lower V p i Y (Z ω)
  c ω := p (remainder V Y (Z ω))
  l ω := (p.comp ((bracket M).flip (Z ω - (1/2 : ℝ) • V.s (delta V Y (Z ω))))).comp V.s

theorem error_formula (Y : M) (Z : Ω → M) (ω : Ω) (f : U) :
    let A := coefficients V p Y Z
    A.c ω + A.l ω f + (tensor V p).T f f (A.v ω) / 3 = weakTerm V p f Y (Z ω) := rfl

end QINilpotent.PaperI.Powers
