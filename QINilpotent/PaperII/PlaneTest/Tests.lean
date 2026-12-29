module

public import QINilpotent.PaperII.PlaneTest.Closed

/-! All chamber projections belong to the same space of weighted closed forms. -/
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

omit h in
noncomputable def tested (μ : Measure E) [IsAddHaarMeasure μ] (l : LipschitzWith k f) (d : ℕ) :
    Submodule ℝ (Form V d) :=
  ⨅ (K : Set (V →L[ℝ] V)) (m : MeasurableSet K),
    OrbitForms.closed μ l (LocalWeights.restrict OrbitForms.one (m.preimage (measurable_entry f))) d

omit h in
theorem tested_iff (l : LipschitzWith k f) :
    α ∈ tested μ l d ↔ ∀ K : Set (V →L[ℝ] V), MeasurableSet K →
      weakClosed μ (fun z => (entry f ⁻¹' K).indicator (1 : E → ℝ) z •
        α.compContinuousLinearMap (fderiv ℝ f z)) := by
  simp only [tested,Submodule.mem_iInf,OrbitForms.mem_closed]

theorem tests (j : ClosedGroup J) (l : LipschitzWith k f)
    (s : ∀ᵐ z ∂μ, plane f z ∈ orbit J R) :
    FormSpan.Tests J B (tested μ l (finrank ℝ B)) := by
  have t := (GenericFrame.mem j).and (h.exchange f s)
  apply FormSpan.dense_tests (GenericFrame.dense t)
  intro A a ν
  exact (tested_iff l).mpr fun _ m => h.single l a.1 a.2 m ν

end Chart

end QINilpotent.PaperII.PlaneTest
