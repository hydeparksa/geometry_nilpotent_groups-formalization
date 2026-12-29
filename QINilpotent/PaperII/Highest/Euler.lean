module

public import QINilpotent.PaperII.Highest.Neutral

/-! A noncommuting highest space of dimension at least
two would furnish the fixed class in the Euler test. The
restriction of its weight to the derived algebra is nonzero. -/
@[expose] public section
namespace QINilpotent.PaperII.HighestSpace
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {a : V ≃ₗ[ℝ] V} {k l : ℝ≥0}

theorem commuting (r : Reduced H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (d : 2 ≤ finrank ℝ (hSpace T μ)) :
    ¬ Euler.Noncommuting e (i.comp (hSpace T μ).subtype) := by
  intro b
  obtain ⟨_,hf,hi⟩ := r.normal.bilip
  have a : Adapted.Irreducible (fullGroup H.horizontal) := r.irreducible.full H hf hi
  have w := weight_nonzero p.torus p.closed r.polar p.regular a p.highest r.noncompact
  have k := Face.leaf_euler H p.closed le_rfl d b
  have z := Face.top_test r.polar (.self _) p.torus p.regular s u w k
  exact CompactCase.failure r.normal (Coercivity.global_of_tests vol r.polar a r.third (.inr z))

end QINilpotent.PaperII.HighestSpace
