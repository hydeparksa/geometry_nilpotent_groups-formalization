module

public import QINilpotent.PaperII.Reduction.Frame
public import QINilpotent.PaperII.Minimal.Rank

/-! Reach the conclusions of §8 directly from the least-rank
counterexample of §2. Only the horizontal frame changes. -/
@[expose] public section
namespace QINilpotent.PaperII.Reduction
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Separation
open scoped RealInnerProductSpace InnerProduct

section General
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
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0} {g h : G} {z : H.horizontal.H E}
    {a : V →ₗ[ℝ] V} {f : G → G}

structure Reduced (H : Stratified e D i c) (vol : Measure G) (B : G ≃ G) : Prop where
  polar : PolarGroup (fullGroup H.horizontal)
  first : H.tensor.first = ⊥
  third : ∃ x y z, H.tensor.T x y z ≠ 0
  normal : Normalised H.horizontal vol B
  irreducible : irreducibleBlocks H.horizontal vol B
  simple : Graph.Simple (fullGroup H.horizontal) ⊤
  noncompact : derived (alg (fullGroup H.horizontal)) ⊓ symmetric V ≠ ⊥

end General

theorem minimal {c : ℕ} (M : MinimalCase c) :
    ∃ b : EuclideanSpace ℝ (Fin (finrank ℝ M.V)) ≃ₗ[ℝ] M.V,
      Reduced (reframe M.H b) M.μ M.B := by
  obtain ⟨b,p⟩ := mult_metric M.H M.full_irreducible
  have n := frame_normal M.H b M.normal
  have j := frame_blocks M.H b M.irreducible
  have f := frame_first M.H b M.first
  have a : ∃ x y z, (reframe M.H b).tensor.T x y z ≠ 0 := by
    obtain ⟨x,y,z,h⟩ := M.third
    obtain ⟨x,rfl⟩ := b.surjective x
    obtain ⟨y,rfl⟩ := b.surjective y
    obtain ⟨z,rfl⟩ := b.surjective z
    exact ⟨x,y,z,h⟩
  obtain ⟨s,w⟩ := red_reduction p f a n j
  exact ⟨b,p,f,a,n,j,s,w⟩

end QINilpotent.PaperII.Reduction
