module

public import QINilpotent.PaperII.TripleSelection.Contradiction

/-! Paper II §15, split:volumes. Every row of the marked-face table supplies a forbidden homology class. -/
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
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {m : Model H W}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
open Table
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
include f r₀

theorem split_volumes (v : FiveRows f m) : False := by
  cases v with
  | adjoint s row =>
    exact s.excludeA f r₀ row.diagram row.bracket
  | spin s t u row =>
    exact s.excludeB f r₀ row.diagram row.bracket t u
  | primitive s t u row =>
    exact s.excludeC f r₀ row.diagram row.bracket t u
  | short s t u row =>
    refine s.exclude_triple f r₀ (p := shortCut) (τ := ![2,1])
      (by rw [row.diagram]; exact .short) ?_ t u
    refine ⟨by simp,?_⟩
    intro n
    have e := (s.rowS1 f row.diagram).zero
    rw [show midS 1 = centre ![2,1] 1 from rfl,n,finrank_bot] at e
    contradiction
  | long s t u row =>
    refine s.exclude_triple f r₀ (p := longCut) (τ := ![3,2])
      (by rw [row.diagram]; exact .long) ?_ t u
    refine ⟨by simp,?_⟩
    intro n
    have e := (s.rowL1 f row.diagram).zero
    rw [show midL 1 = centre ![3,2] 1 from rfl,n,finrank_bot] at e
    contradiction

end Frame

end QINilpotent.PaperII.Higher
