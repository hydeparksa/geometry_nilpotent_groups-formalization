module

public import QINilpotent.PaperII.MarkedPath.Stem

/-! A proper connected face has an outgoing edge. The comparison prevents the simple path from exhausting the diagram. -/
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

theorem outgoing (j : J ⊆ nodes (fullGroup H.horizontal) Y) (k : α ∈ J) (t : piece μ J ≠ ⊤) :
    ∃ γ ∈ J, ∃ β ∈ nodes (fullGroup H.horizontal) Y, β ∉ J ∧ β (sharp T γ) < 0 := by
  by_contra! h
  have v : nodes (fullGroup H.horizontal) Y ⊆ J := by
    intro β b
    have g := f.connected r₀ (j k) b
    clear b
    induction g with
    | refl => exact k
    | @tail δ β _ p ih =>
      by_contra n
      exact (h δ ih β p.2.1 n).not_gt (by rw [sharp_symm]; exact p.2.2)
  exact t (by rw [Subset.antisymm j v,f.whole])

theorem next_node (s : Stem (fullGroup H.horizontal) Y μ α J γ η) :
    ∃ β ∈ nodes (fullGroup H.horizontal) Y, β ∉ J ∧ β (sharp T γ) < 0 := by
  have e := f.trial_commutes r₀ s.subset s.start s.marked s.width
    (fun δ k => (s.lengths δ k).le)
  obtain ⟨δ,j,β,b,n,u⟩ := f.outgoing r₀ s.subset s.start (e.proper r₀.third)
  by_cases k : δ = γ
  · subst δ; exact ⟨_,b,n,u⟩
  rw [sharp_symm,s.closed_off _ j k _ b n] at u
  exact (lt_irrefl _ u).elim

end Frame

end QINilpotent.PaperII.Higher
