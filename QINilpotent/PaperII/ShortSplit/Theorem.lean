module

public import QINilpotent.PaperII.ShortSplit.Propagation
public import QINilpotent.PaperII.ShortMarks.Theorem

/-! Paper II §19, short:splitform. Propagation gives a line at every simple root. The derived symmetric torus is then a self-normalising Cartan with real diagonal adjoint action. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open FaceOrbit
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {J : Set (T →ₗ[ℝ] ℝ)} {η : T →ₗ[ℝ] ℝ}
open Edge RankOne


namespace Context
variable (r : Context H vol B)
include r

theorem split (p : Generated (fullGroup H.horizontal) Y μ)
    (l : finrank ℝ (hSpace T μ) = 1) (rank : (nodes (fullGroup H.horizontal) Y).Nontrivial) :
    DerivedSplit.Split p := by
  apply DerivedSplit.split_of_lines p l
  apply r.propagate_lines p l
  intro α a b
  obtain ⟨q,m,_,t⟩ := r.marks p l (rank.exists_ne α) a b
  exact ⟨q,m,t⟩

theorem frame (h : Summit (fullGroup H.horizontal) Y μ x) (t : TopWeight Y μ)
    (s : Separates Y (hWeights T)) (rank : (nodes (fullGroup H.horizontal) Y).Nontrivial) :
    Higher.Frame (fullGroup H.horizontal) Y μ x :=
  ⟨h,t,s,r.split h.toGenerated h.line rank,rank⟩

end Context

end QINilpotent.PaperII.Short
