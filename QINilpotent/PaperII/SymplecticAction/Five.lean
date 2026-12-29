module

public import QINilpotent.PaperII.SymplecticAction.Classes

/-! The sign test excludes the symplectic standard face, completing the marked diagram part of split:five. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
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

theorem no_standard (s : Sole (fullGroup H.horizontal) Y μ α)
    (c : Chain3 (fullGroup H.horizontal) Y α β γ 2 1) : False := by
  obtain ⟨P,p⟩ := unit_exists c.left.1
  obtain ⟨Q,q⟩ := unit_exists c.middle.1
  obtain ⟨R,r⟩ := unit_exists c.right.1
  have d : Six (fullGroup H.horizontal) Y μ α β γ x P Q R := ⟨f,s,c,p,q,r⟩
  have h := return_full α β γ
  have l : Wall.Full {α,β,γ} (Six.doubleLoss α β γ) := h.add h.mem
  have sep := c.separates f.toChamber (by decide) (by decide) l
  have v : EvenLoss {α,β,γ} (Six.doubleLoss α β γ) := ⟨_,h.mem,rfl⟩
  apply d.proper r₀
  by_cases z : Six.centre e i x P Q R = 0
  · exact (f.simple_sign c.subset v (by decide : Even 4) sep
      (d.abelian r₀ (d.commute r₀ z)) (no_test r₀)).1
  exact (f.simple_sign c.subset ⟨_,l.mem,rfl⟩ (by decide : Even 8)
    (c.separates f.toChamber (by decide) (by decide) (l.add l.mem))
    (d.heisenberg r₀ z) (no_test r₀)).1

theorem five_diagrams : Five (fullGroup H.horizontal) Y μ := by
  rcases f.candidates r₀ with h|⟨α,β,γ,s,c⟩
  · exact h
  exact (f.no_standard r₀ s c).elim

end Frame

end QINilpotent.PaperII.Higher
