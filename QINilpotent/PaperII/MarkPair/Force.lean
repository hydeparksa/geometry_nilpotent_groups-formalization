module

public import QINilpotent.PaperII.MarkPair.Drop

/-! Use two lost weights to apply the full-support conclusion of the wall theorem. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include f r₀

theorem full_support (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (t : Path.Commutes e i (piece μ J))
    (p : α ∈ active (fullGroup H.horizontal) Y μ) (k : α ∈ J)
    (u : Wall.Full J ξ) (r : μ-ξ ∈ hWeights T)
    (s : ∀ α ∈ J, ∃ η, Uses J α η ∧ ξ ≠ η ∧ μ-η ∈ hWeights T) :
    -ξ ∈ adjointWeights (fullGroup H.horizontal) T := by
  have v := facts.support f j t ⟨_,k,p⟩
    (f.wide_of_full j u r s)
  obtain ⟨y,h,n⟩ := mem_weights.mp r
  obtain ⟨X,m,l⟩ := v ξ u y h
  exact mem_adjointWeights.mpr ⟨X,m,by intro w; exact n (by rw [← l,w]; rfl)⟩

theorem two_full (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (t : Path.Commutes e i (piece μ J))
    (p : α ∈ active (fullGroup H.horizontal) Y μ) (k : α ∈ J)
    (u : Wall.Full J ξ) (r : μ-ξ ∈ hWeights T)
    (v : Wall.Full J η) (s : μ-η ∈ hWeights T) (n : ξ ≠ η) :
    -ξ ∈ adjointWeights (fullGroup H.horizontal) T :=
  f.full_support r₀ j t p k u r (fun _ m => ⟨η,v.contains _ m,n,s⟩)

end Frame

end QINilpotent.PaperII.Higher
