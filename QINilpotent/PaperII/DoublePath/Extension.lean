module

public import QINilpotent.PaperII.DoublePath.Length

/-! The comparison forces an outgoing edge at one of the endpoints of the double bond. -/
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

theorem long_exit : ∃ δ ∈ nodes (fullGroup H.horizontal) Y, δ ∉ insert β J ∧
    (Bond γ δ 1 1 ∨ Bond β δ 1 1) := by
  have v := insert_subset v₀ s₀.subset
  have l := mem_insert_of_mem β s₀.start
  have w : ∀ δ ∈ insert β J, factor δ ≤ 2 * factor α := by
    rintro δ (rfl|m)
    · have h := s₀.scale v₀ e₀
      norm_num at h
      exact h.ge
    rw [s₀.lengths _ m]
    linarith [s₀.pos]
  have p := f.trial_proper r₀ v l s₀.marked (s₀.long_trial v₀ n₀ e₀) w
  obtain ⟨ρ,b,δ,d,n,h⟩ := f.outgoing r₀ v l p
  have kn : δ ∉ J := fun m => n (.inr m)
  have u := e₀.negative (by decide) s₀.end_ne
  refine ⟨δ,d,n,?_⟩
  rcases b with b|b
  · subst ρ
    exact .inr (f.beside_double v₀ s₀.end_node d (by rwa [sharp_symm]) h
      (fun a => kn (a ▸ s₀.tip)) e₀.flip rfl)
  by_cases k : ρ = γ
  · subst ρ
    exact .inl (f.beside_double s₀.end_node v₀ d u h (fun a => n (.inl a.symm)) e₀ rfl)
  rw [sharp_symm,s₀.closed_off _ b k _ d kn] at h
  exact (lt_irrefl _ h).elim

omit f r₀ [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem before_short (w : δ ∈ nodes (fullGroup H.horizontal) Y)
    (k : δ ∉ insert β J) (h : Bond γ δ 1 1) : γ = α := by
  by_contra t
  obtain ⟨ρ,l,p,_⟩ := s₀.back t
  exact double_branch s₀.toChamber s₀.end_node v₀ w (s₀.subset l) e₀ h p
    (fun a => k (.inl a.symm)) (fun a => n₀ (a.symm ▸ l))
    (fun a => k (.inr (a.symm ▸ l)))

end Frame

end QINilpotent.PaperII.Higher
