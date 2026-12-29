module

public import QINilpotent.PaperII.Generic.Test

/-! The generic determinant need only be non-zero on the principal orbit. Restrict the source measure to the open condition that some rotation works. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {A B X : E →L[ℝ] E} {a : E ≃ₗ[ℝ] E}
    {U : Submodule ℝ E} {G : Type*} [MeasurableSpace G] {μ : Measure G} [SFinite μ]
    [MeasurableSpace (U →L[ℝ] E)] [BorelSpace (U →L[ℝ] E)] {u : G → U →L[ℝ] E}

theorem generic (h : ClosedGroup J) (m : Measurable u) :
    ∃ B ∈ MatrixGroup.principal J,
      test U.subtypeL B ≠ 0 ∧ ∀ᵐ x ∂μ, LinearMap.range (u x).toLinearMap ∈ orbit J U →
        test (u x) B ≠ 0 := by
  let : MeasurableSpace (E →L[ℝ] E) := borel (E →L[ℝ] E)
  have : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  let S := {L : U →L[ℝ] E | ∃ B ∈ MatrixGroup.principal J, test L B ≠ 0}
  have o : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro L ⟨B,hB,n⟩
    have q : Continuous (fun v => test v B) :=
      (continuous_test U).comp (continuous_id.prodMk continuous_const)
    exact (q.continuousAt.eventually (eventually_ne_nhds n)).mono fun _ d => ⟨B,hB,d⟩
  have t := (continuous_test U).measurable.comp
    ((m.comp (measurable_fst (β := (E →L[ℝ] E)))).prodMk measurable_snd)
  have q : MeasurableSet {p : G × (E →L[ℝ] E) | test (u p.1) p.2 ≠ 0} :=
    (measurableSet_eq_fun t measurable_const).compl
  have ms := o.measurableSet.preimage m
  have d := density (μ := μ.restrict (u ⁻¹' S)) h q (fun x => analytic (u x)) (ae_restrict_mem ms)
    (principal_one J)
  have n : test U.subtypeL 1 ≠ 0 := by
    apply passes.mpr
    intro x y he
    simpa using he
  have w : Continuous (test U.subtypeL) := (continuous_test U).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨B,p,k⟩ := mem_closure_iff_nhds.mp d _ (w.continuousAt.preimage_mem_nhds
    (eventually_ne_nhds n))
  exact ⟨B,k.1,p,((ae_restrict_iff' ms).mp k.2).mono fun _ z a => z (some_test a)⟩

end QINilpotent.PaperII.Short
