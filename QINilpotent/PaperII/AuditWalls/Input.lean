module

public import QINilpotent.PaperII.Higher.Reduction

/-! The shared diagram argument uses three consequences of the wall estimates.
The first proof supplies them from the highest line. The second proof supplies
them separately from proper faces. -/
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

class WallFacts (_r₀ : Reduction.Reduced H vol B) [BorelSpace G] [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] : Prop where
  mark : ∀ {T : Submodule ℝ (V →L[ℝ] V)} {Y : T} {μ α : T →ₗ[ℝ] ℝ} {x : V},
    Frame (fullGroup H.horizontal) Y μ x → α ∈ nodes (fullGroup H.horizontal) Y →
    α ∈ active (fullGroup H.horizontal) Y μ →
      μ (coroot α) = 1 ∧ Path.Commutes e i (piece μ {α})
  moving : ∀ {T : Submodule ℝ (V →L[ℝ] V)} {Y : T} {μ α β : T →ₗ[ℝ] ℝ} {x : V},
    Frame (fullGroup H.horizontal) Y μ x → α ∈ nodes (fullGroup H.horizontal) Y →
    α ∈ active (fullGroup H.horizontal) Y μ → β ∈ nodes (fullGroup H.horizontal) Y →
    β ∈ active (fullGroup H.horizontal) Y μ → β ≠ α →
    ∃ A, ∃ k : A ∈ operators (Mstar (fullGroup H.horizontal) Y),
      (mem_Mstar.mp k).1.twist α ≠ α
  support : ∀ {T : Submodule ℝ (V →L[ℝ] V)} {Y : T} {μ : T →ₗ[ℝ] ℝ} {x : V}
    {J : Set (T →ₗ[ℝ] ℝ)}, Frame (fullGroup H.horizontal) Y μ x →
    J ⊆ nodes (fullGroup H.horizontal) Y → Path.Commutes e i (piece μ J) →
    (∃ α ∈ J, α ∈ active (fullGroup H.horizontal) Y μ) →
    Wide (fullGroup H.horizontal) Y μ J → ∀ ξ, Wall.Full J ξ →
      Wall.Reached (fullGroup H.horizontal) μ ξ x

instance (priority := low) firstWalls (r₀ : Reduction.Reduced H vol B) : WallFacts r₀ where
  mark f a m := by
    have h := WallLine.mult_proper r₀ f.toGenerated f.maximum f.sep a m (f.reduced a) (f.proper a)
    exact ⟨h.2.1,h.2.2.1⟩
  moving f a m b l n :=
    (WallLine.mult_proper r₀ f.toGenerated f.maximum f.sep a m (f.reduced a) (f.proper a)).2.2.2
      _ b l n
  support f j t a w := by
    obtain ⟨α,k,p⟩ := a
    have h := Wall.mult_wall r₀ f.toGenerated f.maximum f.sep j t (Wall.dimension f.toGenerated p k) w
    exact h.reached _ f.top f.nonzero

end QINilpotent.PaperII.Higher
