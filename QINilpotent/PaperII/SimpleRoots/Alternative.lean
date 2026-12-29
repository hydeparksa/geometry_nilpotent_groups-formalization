module

public import QINilpotent.PaperII.SimpleRoots.Single

/-! One multiple simple root forces the entire positive system to consist of this root. -/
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

def Single (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (α : T →ₗ[ℝ] ℝ) :=
  positive M Y = {α} ∧ Strings.Reduced M α ∧ 1 < multiplicity M α

def Lines (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) :=
  ∀ α ∈ nodes M Y, multiplicity M α = 1

theorem alternative (r : Reduction.Reduced H vol B)
    (g : Generated (fullGroup H.horizontal) Y μ) (u : TopWeight Y μ)
    (s : Separates Y (hWeights T)) :
    Lines (fullGroup H.horizontal) Y ∨ ∃ α, Single (fullGroup H.horizontal) Y α := by
  by_cases l : Lines (fullGroup H.horizontal) Y
  · exact .inl l
  unfold Lines at l
  push Not at l
  obtain ⟨β,b,k⟩ := l
  obtain ⟨α,a,v,t⟩ := linked_active g b
  have h := active_reduced r g u s a v
  have q : piece μ {α} = ⊤ := by
    by_contra n
    exact k (mult_path r g u s a v h n b t)
  have f := only_positive g.toChamber a h q
  have e : β = α := mem_singleton_iff.mp (f ▸ b.1)
  subst β
  exact .inr ⟨α,f,h,(one_or_many a).resolve_left k⟩

end QINilpotent.PaperII.SimpleRoots
