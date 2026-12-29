module

public import QINilpotent.PaperII.LastClass.Test

/-! Paper II §12, mult:simple. All active simple roots in a reduced counterexample are reduced roots. -/
@[expose] public section
namespace QINilpotent.PaperII.SimpleRoots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Propagation FaceOrbit

open NNReal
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

theorem active_reduced (r : Reduction.Reduced H vol B)
    (g : Generated (fullGroup H.horizontal) Y μ) (u : TopWeight Y μ)
    (s : Separates Y (hWeights T)) (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (v : α ∈ active (fullGroup H.horizontal) Y μ) :
    Strings.Reduced (fullGroup H.horizontal) α := by
  intro long
  have pos : 0 < (α+α) Y := add_pos a.1.1 a.1.1
  have p : Pair (fullGroup H.horizontal) Y α := ⟨g.toChamber,a.1,pos,long⟩
  have d : ActivePair (fullGroup H.horizontal) Y μ α :=
    ⟨g,p.short,p.long,v,Quarter.mult_multiple r g u s⟩
  obtain ⟨_,hf,hi⟩ := r.normal.bilip
  have irr := r.irreducible.full H hf hi
  exact CompactCase.failure r.normal
    (global_of_tests vol r.polar irr r.third (.inr (LastClass.active_pair d a)))

end QINilpotent.PaperII.SimpleRoots
