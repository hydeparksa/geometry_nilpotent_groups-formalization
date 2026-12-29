module

public import QINilpotent.PaperII.PlaneTest.Chart

/-! Fubini for the common chart on one Euclidean leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {F : U → V →L[ℝ] V}
variable {f : E → V} {k : ℝ≥0} {α β : Form V d}
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {K : Set (V →L[ℝ] V)}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure E} [IsAddHaarMeasure μ]
namespace Chart
variable (h : Chart J R B P F)
include h

omit [MeasurableSpace V] [BorelSpace V] in
theorem exchange (f : E → V)
    (m : ∀ᵐ z ∂μ, plane f z ∈ orbit J R) :
    ∀ᶠ A in GenericFrame.generic J, ∀ᵐ z ∂μ, ∃ u, push A (plane f z) = push (F u) R := by
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  apply GenericFrame.exchange
  · have c : Continuous (fun p : (V →L[ℝ] V) × (E →L[ℝ] V) => p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    let l (p : E × (V →L[ℝ] V)) := p.2.comp (fderiv ℝ f p.1)
    have s : Measurable l := c.measurable.comp
      (measurable_snd.prodMk ((measurable_fderiv ℝ f).comp measurable_fst))
    have e : {p : E × (V →L[ℝ] V) | ∃ u, push p.2 (plane f p.1) = push (F u) R} =
        (projector ∘ l) ⁻¹' range (fun u => (push (F u) R).starProjection) := by
      ext p
      simp only [Set.mem_ofPred,mem_preimage,Function.comp_apply,l,projector,range_push,plane,mem_range]
      exact ⟨fun ⟨u,a⟩ => ⟨u,congrArg (fun S : Submodule ℝ V => S.starProjection) a.symm⟩,
        fun ⟨u,a⟩ => ⟨u,(faithful a).symm⟩⟩
    rw [e]
    exact h.full.measurableSet_range.preimage (measurable_projector.comp s)
  filter_upwards [m] with z b using h.generic _ b

end Chart

end QINilpotent.PaperII.PlaneTest
