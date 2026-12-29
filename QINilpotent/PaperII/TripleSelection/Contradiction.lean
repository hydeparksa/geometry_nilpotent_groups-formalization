module

public import QINilpotent.PaperII.TripleSelection.Adjust

/-! The internal weight remains strictly positive after the parity adjustment, contradicting the sign conclusion in either G₂ row. -/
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
    {d : Listing (fullGroup H.horizontal) Y μ (Fin 2)}
    {a₀ : Option (Fin 2) → ℤ} {m : Model H W}
    {r₁ r₂ : List (Fin 2)} {a b : Option (Fin 2) → ℤ} {o l : (Fin 2)} {z w : W} {P : Submodule ℝ W}
    {τ : Fin 2 → ℤ} {p : Ramp (Fin 2)} {F₀ : Finset (Option (Fin 2) → ℤ)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem exclude_triple (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (h : TripleRow d.matrix p τ) (u : s₀.present (centre τ 1))
    (t : TripleEdge (fullGroup H.horizontal) Y α β) (g : d.root = ![α,β]) : False := by
  obtain ⟨F,v,w⟩ := s₀.triple_selection h
  obtain ⟨a,n,C,k,r,z,l⟩ := s₀.adjustment h u (total F none)
  refine v.obstruction f r₀ h.dominant.1 k (r none) rfl ?_ (even_coordinates (τ := τ) l ?_) ?_ ?_
  · refine add_nonneg (Finset.sum_nonneg ?_) r
    intro b m
    exact Serre.piece_nonneg (s₀.support.occurs ((v.mem b).mp m).1)
  · rw [map_add,z,add_zero]
    exact w
  · rw [g,pair_range]
    exact t.separates d.toChamber
  · apply h.detects
    rw [h.score,map_add,z,add_zero,total,_root_.map_sum,Finset.sum_apply,Finset.sum_apply,
      ← Finset.sum_add_distrib]
    apply Finset.sum_pos
    · intro b m
      rw [← h.score]
      exact ((v.mem b).mp m).2
    exact Finset.card_pos.mp (v.size ▸ v.positive h.dominant.1)

end Spectrum

end QINilpotent.PaperII.Higher
