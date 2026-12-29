module

public import QINilpotent.PaperII.Planes.Coset

/-! Paper II, red:planes in terms of limits of good projections.
The conclusion includes equality with the coset, as needed in red:rows. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π σ : N →* G} {A B : E →ₗ[ℝ] V} {P Q : G → E} {f : G → N} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [LocallyCompactSpace N] [IsIsometricSMul N N] {k l : ℝ≥0}

structure Parallel (H : Stratified e D i c) (K : Stratified d D' j c')
    (μ : Measure G) (f : G → N) (T : Submodule ℝ E) : Prop where
  fixed : ∀ᵐ x ∂μ, plane H K f x = T
  coset : range f = {n | (f 1)⁻¹ * n ∈ K.horizontal.H T}

theorem parallel (a : LipschitzWith k f) (b : AntilipschitzWith l f)
    (h : Seen H K μ f) : ∃ T, Parallel H K μ f T := by
  obtain ⟨_,_,u,hu,_⟩ := h.exists
  obtain ⟨_,p,l⟩ := Set.Nonempty.of_closure (s := available H K f) ⟨u,hu⟩
  have t := p.fixed a.locallyLipschitz l h
  refine ⟨_,?_,p.coset (Flow.closed a b) t⟩
  filter_upwards [p.planes a.locallyLipschitz l h] with x hx
  rw [hx,t]

end QINilpotent.PaperII.Planes
