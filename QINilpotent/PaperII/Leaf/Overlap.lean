module

public import QINilpotent.PaperII.Leaf.Atlas

/-! At almost every full-rank point of a parametrisation,
any other sheet through its image has the same tangent plane.
Pull a Lipschitz extension of the inverse back to the first sheet. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {f g : E → W} {k l : ℝ≥0}

noncomputable abbrev plane (f : E → W) (x : E) :=
  LinearMap.range (fderiv ℝ f x).toLinearMap

omit [MeasurableSpace W] [BorelSpace W] in
theorem overlap (hf : LipschitzWith k f) (hg : Continuous g) {p : W → E}
    (hp : LipschitzWith l p) :
    ∀ᵐ x ∂μ, g (p (f x)) = f x → DifferentiableAt ℝ g (p (f x)) →
    Function.Injective (fderiv ℝ f x) → plane f x = plane g (p (f x)) := by
  let s := {x | g (p (f x)) = f x}
  have e : IsClosed s :=
    isClosed_eq (hg.comp (hp.continuous.comp hf.continuous)) hf.continuous
  filter_upwards [ae_unique_diff e.measurableSet,hf.ae_differentiableAt,
    (hp.comp hf).ae_differentiableAt] with x u dx dp
  intro h dg hi
  have t := (dg.hasFDerivAt.comp x dp.hasFDerivAt).hasFDerivWithinAt (s := s)
  have w : EqOn f (g ∘ (p ∘ f)) s := fun _ h => Eq.symm h
  have a := (u h).eq dx.hasFDerivAt.hasFDerivWithinAt (t.congr w h.symm)
  apply Submodule.eq_of_le_of_finrank_le
  · unfold plane
    rw [a]
    exact LinearMap.range_comp_le_range _ _
  · unfold plane
    rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ f x).toLinearMap) hi]
    exact LinearMap.finrank_range_le _

end QINilpotent.PaperII.Leaf
