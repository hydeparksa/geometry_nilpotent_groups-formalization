module

public import QINilpotent.PaperII.DoublePath.Candidates

/-! A double bond produces either the spin face or one of the two short markings of the symplectic diagram. -/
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
variable {ρ ψ τ ζ : T →ₗ[ℝ] ℝ}
variable (s₀ : Stem (fullGroup H.horizontal) Y μ α J γ η)
include s₀
variable (v₀ : β ∈ nodes (fullGroup H.horizontal) Y) (n₀ : β ∉ J) (e₀ : Bond γ β 2 1)
include v₀ n₀ e₀

theorem double_case : Candidates (fullGroup H.horizontal) Y μ := by
  obtain ⟨δ,w,k,h|h⟩ := f.long_exit r₀ s₀ v₀ n₀ e₀
  · have u := before_short s₀ v₀ n₀ e₀ w k h
    subst γ
    have o := f.outer s₀.node v₀ w (e₀.negative (by decide) s₀.ne) (h.negative one_pos s₀.ne)
      (fun a => k (.inl a.symm))
    exact .inl (.primitive (α := δ) (γ := β) s₀.toSole ⟨w,s₀.node,v₀,h.flip,e₀,o⟩)
  by_cases t : γ = α
  · subst γ
    have g := ne_of_positive v₀.1
    have o := f.outer v₀ s₀.node w (e₀.flip.negative one_pos g) (h.negative one_pos g)
      (fun a => k (.inr (a ▸ s₀.start)))
    exact .inl (.spin (α := δ) (β := β) s₀.toSole ⟨w,v₀,s₀.node,h.flip,e₀.flip,o⟩)
  have r := (s₀.before_long v₀ n₀ e₀ w k h t).2
  exact .inr ⟨α,γ,β,s₀.toSole,s₀.node,s₀.end_node,v₀,r.flip,e₀,
    s₀.closed_off _ s₀.start (Ne.symm t) _ v₀ n₀⟩

end Frame

end QINilpotent.PaperII.Higher
