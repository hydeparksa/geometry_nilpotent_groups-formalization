module

public import QINilpotent.PaperII.DoublePath.Triple

/-! Maximise the simple path by inclusion. Its last vertex must encounter a multiple bond. -/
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

theorem multiple_exit (s : Sole (fullGroup H.horizontal) Y μ α) :
    ∃ J γ η, Stem (fullGroup H.horizontal) Y μ α J γ η ∧
      ∃ β ∈ nodes (fullGroup H.horizontal) Y, β ∉ J ∧ β (sharp T γ) < 0 ∧ ¬ Bond γ β 1 1 := by
  let R := {J | ∃ γ η, Stem (fullGroup H.horizontal) Y μ α J γ η}
  have fin : R.Finite := (finite_nodes f.toChamber).powerset.subset
    (by rintro J ⟨_,_,p⟩; exact p.subset)
  obtain ⟨J,⟨γ,η,p⟩,max⟩ := fin.exists_maximalFor id _ ⟨{α},α,α,s.stem⟩
  refine ⟨J,γ,η,p,?_⟩
  by_contra! h
  obtain ⟨β,v,n,m⟩ := f.next_node r₀ p
  have u := h β v n m
  have ext : insert β J ∈ R := by
    refine ⟨β,η+β,p.advance v n u ?_⟩
    intro δ w k l
    by_contra d
    exact f.no_fork r₀ p w k (h _ w k l) v n u d
  exact n (max ext (subset_insert _ _) (mem_insert _ _))

theorem sole_candidates (s : Sole (fullGroup H.horizontal) Y μ α) :
    Candidates (fullGroup H.horizontal) Y μ := by
  obtain ⟨J,γ,η,p,β,v,n,h,b⟩ := f.multiple_exit r₀ s
  rcases (bonds f.toChamber p.end_node v h).resolve_left b with m|m|m
  · exact (f.no_short_end r₀ p v n m).elim
  · exact f.double_case r₀ p v n m
  exact .inl (f.triple_case r₀ p v n m)

theorem candidates : Candidates (fullGroup H.horizontal) Y μ := by
  obtain ⟨α,u,m⟩ := f.marked
  by_cases k : ∀ β ∈ nodes (fullGroup H.horizontal) Y, β ∈ active (fullGroup H.horizontal) Y μ → β = α
  · exact f.sole_candidates r₀ (α := α) ⟨f.toGenerated,u,m,f.mark_one r₀ u m,k⟩
  push Not at k
  obtain ⟨β,v,n,h⟩ := k
  obtain ⟨a,b⟩ := f.single_edge r₀ u m v n h.symm
  exact .inl (.adjoint u v m n ⟨by simpa using b,by simpa using a⟩)

end Frame

end QINilpotent.PaperII.Higher
