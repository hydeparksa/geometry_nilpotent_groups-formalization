module

public import QINilpotent.PaperI.WordComparison.Second

/-! In degree three the power condition in the comparison is automatic. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Type*} [Group A] [TopologicalSpace A] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {a : ExpChart A T} {S : Action A (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H] {N : LieIdeal ℝ H}
    {θ : T →ₗ[ℝ] Values H (Hilbert μ)}
    {U Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (P : Piece (third N) (fourth N) Z)
    {E : Submodule ℝ U} (J : Subgroup A)

theorem eligible_triple :
    Eligible V J (fun l => errorSize V l a S θ) E P.p := by
  apply third_eligible
  intro g _ p _ _
  have he : (eta V.p θ).flip 0 = 0 := LinearMap.ext fun x => map_zero (eta V.p θ x)
  rw [errorSize,he,Scalar.integral]
  simp [Scalar.segment,Scaling.zero]

end QINilpotent.PaperI.Geometry
