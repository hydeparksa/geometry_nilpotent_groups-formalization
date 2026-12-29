module

public import QINilpotent.PaperII.AuditWalls.Input

/-! Every active wall is proper. Its mark is one and its horizontal space commutes. -/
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

theorem mark_one (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (m : α ∈ active (fullGroup H.horizontal) Y μ) : μ (coroot α) = 1 :=
  (facts.mark f a m).1

theorem on_wall (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (m : α ∈ active (fullGroup H.horizontal) Y μ) : Path.Commutes e i (piece μ {α}) :=
  (facts.mark f a m).2

theorem moving (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (m : α ∈ active (fullGroup H.horizontal) Y μ)
    (b : β ∈ nodes (fullGroup H.horizontal) Y) (l : β ∈ active (fullGroup H.horizontal) Y μ)
    (n : β ≠ α) : ∃ A, ∃ k : A ∈ operators (Mstar (fullGroup H.horizontal) Y),
        (mem_Mstar.mp k).1.twist α ≠ α :=
  facts.moving f a m b l n

theorem first_relation (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (b : X ∈ rootSpace (fullGroup H.horizontal) T (-α)) :
    e.ad (i x) (i (X x)) = 0 := by
  by_cases m : α ∈ active (fullGroup H.horizontal) Y μ
  · have h := start_le μ {α} f.top
    exact f.on_wall r₀ a m x h _ (preserves (AddSubmonoid.subset_closure (mem_singleton α)) b _ h)
  rw [f.kill f.highest a.1 m b f.top,map_zero,map_zero]

end Frame

end QINilpotent.PaperII.Higher
