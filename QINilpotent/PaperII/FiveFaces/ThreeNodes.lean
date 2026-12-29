module

public import QINilpotent.PaperII.FiveFaces.TwoNodes

/-! Indexing the two three-node faces with their prescribed markings. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Table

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
include f r₀

theorem numberedB (s : Sole (fullGroup H.horizontal) Y μ γ)
    (k : Chain3 (fullGroup H.horizontal) Y α β γ 1 2) :
    ∃ d : Listing (fullGroup H.horizontal) Y μ (Fin 3), d.root = ![α,β,γ] ∧ d.matrix = bThree := by
  let d := f.listing r₀ ![α,β,γ] k.nodes_in (k.inj one_pos) 2 s.marked
  refine ⟨d,rfl,Listing.datum_eq ?_⟩
  exact d.triple_matrix (m := 0) (n := 0) (k₁ := 1) rfl k
    (by simpa using s.inactive k.left k.ends_ne)
    (by simpa using s.inactive k.middle (k.last_ne one_pos))
    (by simpa using s.value)

theorem numberedC (s : Sole (fullGroup H.horizontal) Y μ β)
    (k : Chain3 (fullGroup H.horizontal) Y α β γ 2 1) :
    ∃ d : Listing (fullGroup H.horizontal) Y μ (Fin 3), d.root = ![α,β,γ] ∧ d.matrix = cThree := by
  let d := f.listing r₀ ![α,β,γ] k.nodes_in (k.inj two_pos) 1 s.marked
  refine ⟨d,rfl,Listing.datum_eq ?_⟩
  exact d.triple_matrix (m := 0) (n := 1) (k₁ := 0) rfl k
    (by simpa using s.inactive k.left k.first_ne)
    (by simpa using s.value)
    (by simpa using s.inactive k.right (k.last_ne two_pos).symm)

end Frame

end QINilpotent.PaperII.Higher
