module

public import QINilpotent.PaperII.Reduction.Blocks

/-! Paper II, red:reduction. The identity component acts
irreducibly and the derived Lie algebra has a non-zero symmetric
part. Irreducibility is expressed by generation from every
non-zero vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Reduction
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Separation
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
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0} {g h : G} {z : H.horizontal.H E}
    {a : V →ₗ[ℝ] V} {f : G → G}

theorem red_reduction (p : PolarGroup (fullGroup H.horizontal)) (zero : H.tensor.first = ⊥)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal vol B)
    (irr : irreducibleBlocks H.horizontal vol B) :
    Graph.Simple (fullGroup H.horizontal) ⊤ ∧
      derived (alg (fullGroup H.horizontal)) ⊓ symmetric V ≠ ⊥ := by
  have nc := Pairs.red_compact p zero nz n irr
  have : Nontrivial V := by
    obtain ⟨x,y,z,h⟩ := nz
    exact ⟨x,0,fun t => h (by rw [t]; simp)⟩
  refine ⟨⟨top_ne_bot,fun _ _ _ _ => Submodule.mem_top,?_⟩,nc⟩
  intro x _ k
  by_contra v
  obtain ⟨T,t⟩ := torus_exists (fullGroup H.horizontal)
  obtain ⟨Y,r,s⟩ := t.generic (closed_full H) Set.finite_empty
  rw [Set.union_empty] at s
  obtain ⟨μ,u⟩ := top_exists t.toCommuting Y
  have g := Loss.generated p zero nz n irr t r s u
  obtain ⟨a,h,w⟩ := RowLeaves.red_rows n irr nc g u s
  have b := blocks g u s k (Submodule.mem_span_singleton_self x) (fun d => v d.ge) a h
  apply w
  intro _ _ _ _ _ _ q
  exact (Separation.red_separate b q).2

end QINilpotent.PaperII.Reduction
