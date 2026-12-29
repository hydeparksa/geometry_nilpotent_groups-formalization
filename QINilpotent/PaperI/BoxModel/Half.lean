module

public import QINilpotent.PaperI.BoxModel.Block

/-! Stretching at fixed aspect ratio induces the identity on the quotient retaining just half-weight generators. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open MeasureTheory.Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable [IsIsometricSMul G G] {ι : Type*} [Fintype ι] (f : Flag.Frame H.tensor ι)
    {A : V ≃ₗ[ℝ] V} {K J : ℝ≥0} {B : G ≃ G} {o : G}

omit [Fintype ι] [IsIsometricSMul G G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem stretch_half (t : ℝ) (v : V) :
    (Cones.aboveHalf f).mkQ (stretch f 1 t v) = (Cones.aboveHalf f).mkQ v := by
  let R := (Cones.aboveHalf f).mkQ
  have he : R.comp (stretch f 1 t) = R := by
    refine f.e.ext fun j => ?_
    rw [LinearMap.comp_apply,stretch_basis,map_smul]
    rcases (show 1/2 ≤ f.w j from (f.bounds j).1).eq_or_lt with h|h
    · simp [side,← h]
    · have hz : R (f.e j) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span ⟨j,h,rfl⟩)
      rw [hz,smul_zero]
  exact LinearMap.congr_fun he v

attribute [local instance] Horizontal.normal_I
omit [Fintype ι] in
theorem stretch_coset (t : ℝ) (v : V) :
    (H.horizontal.lift (stretch f 1 t v) : G ⧸ H.horizontal.I (Cones.aboveHalf f)) =
      H.horizontal.lift v := by
  rw [← H.quotient_lift,← H.quotient_lift,stretch_half H f]

end QINilpotent.PaperI.Geometry
