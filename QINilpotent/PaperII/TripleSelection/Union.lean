module

public import QINilpotent.PaperII.TripleSelection.Layer

/-! Accumulate the contributions up to the ambient step without assuming a pattern of non-vanishing in the higher strata. -/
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
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem triple_factors (h : TripleRow d.matrix p τ) (n : ℕ) :
    ∃ F : Finset (Option (Fin 2) → ℤ),
      (∀ a, a ∈ F ↔ s₀.present a ∧ 0 < p.score a ∧ a none ≤ n) ∧
      (∀ a ∈ F, Serre.RealDegree d.matrix a) ∧ ∀ i, Even (internal τ (total F) i) := by
  induction n with
  | zero =>
    refine ⟨∅,?_,by simp,by simp [total]⟩
    intro a
    refine iff_of_false (Finset.notMem_empty _) ?_
    rintro ⟨m,_,l⟩
    have := m.1
    omega
  | succ n ih =>
    obtain ⟨F,u,v,w⟩ := ih
    obtain ⟨G,g,r⟩ := s₀.triple_block h (n+1)
    have l : Disjoint F G := Finset.disjoint_left.mpr fun a k t => by
      have := ((u a).mp k).2.2
      have := ((g.mem a).mp t).2.2
      omega
    refine ⟨F ∪ G,?_,fun a k => (Finset.mem_union.mp k).elim (v a) (g.real a),?_⟩
    · intro a
      rw [Finset.mem_union,u,g.mem,Nat.cast_succ,← and_or_left,← and_or_left]
      exact and_congr_right fun _ => and_congr_right fun _ => by omega
    · rw [total,Finset.sum_union l,map_add]
      exact fun i => (w i).add (r i)

theorem triple_selection (h : TripleRow d.matrix p τ) :
    ∃ F : Finset (Option (Fin 2) → ℤ), Selection s₀ p F ∧ ∀ i, Even (internal τ (total F) i) := by
  obtain ⟨F,u,v,w⟩ := s₀.triple_factors h c
  refine ⟨F,⟨?_,v⟩,w⟩
  intro a
  rw [u]
  exact ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,s₀.ambient_limit k.1⟩⟩

end Spectrum

end QINilpotent.PaperII.Higher
