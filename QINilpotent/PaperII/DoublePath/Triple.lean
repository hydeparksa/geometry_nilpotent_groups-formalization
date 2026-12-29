module

public import QINilpotent.PaperII.DoublePath.Double

/-! A connected diagram with a triple edge consists of its two endpoints. -/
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

theorem triple_edge (u : α ∈ nodes (fullGroup H.horizontal) Y)
    (v : β ∈ nodes (fullGroup H.horizontal) Y) (e : Bond α β 3 1) :
    TripleEdge (fullGroup H.horizontal) Y α β := by
  refine ⟨u,v,e,Subset.antisymm ?_ (insert_subset u (singleton_subset_iff.mpr v))⟩
  intro δ d
  have h := f.connected r₀ u d
  clear d
  induction h with
  | refl => exact mem_insert _ _
  | @tail γ δ _ t ih =>
    have p := e.negative (by decide) (ne_of_positive u.1)
    have q := (sharp_symm δ γ).trans_lt t.2.2
    by_contra n
    rcases ih with g|g
    · subst γ
      exact f.beside_triple u v t.2.1 p q (fun k => n (.inr (mem_singleton_iff.mpr k.symm))) e rfl
    obtain rfl := mem_singleton_iff.mp g
    exact f.beside_triple v u t.2.1 (by rwa [sharp_symm]) q (fun k => n (.inl k.symm)) e.flip rfl

theorem triple_case (s : Stem (fullGroup H.horizontal) Y μ α J γ η)
    (v : β ∈ nodes (fullGroup H.horizontal) Y) (n : β ∉ J)
    (h : Bond γ β 1 3 ∨ Bond γ β 3 1) : Five (fullGroup H.horizontal) Y μ := by
  rcases h with p|p
  · have t := f.triple_edge r₀ v s.end_node p.flip
    have m := s.node
    rw [t.whole] at m
    have w := mem_singleton_iff.mp ((mem_insert_iff.mp m).resolve_left (s.free n).symm)
    exact .long (α := β) s.toSole (w.symm ▸ t)
  have t := f.triple_edge r₀ s.end_node v p
  have m := s.node
  rw [t.whole] at m
  have w := (mem_insert_iff.mp m).resolve_right (fun k => (s.free n) (mem_singleton_iff.mp k).symm)
  exact .short (β := β) s.toSole (w.symm ▸ t)

end Frame

end QINilpotent.PaperII.Higher
