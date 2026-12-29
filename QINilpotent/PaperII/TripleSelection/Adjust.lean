module

public import QINilpotent.PaperII.TripleSelection.Union

/-! A neutral horizontal factor adjusts the total degree when it is odd. It makes no change to the internal weight. -/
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

theorem adjustment (h : TripleRow d.matrix p τ) (u : s₀.present (centre τ 1)) (j : ℤ) :
    ∃ (a : Option (Fin 2) → ℤ) (n : ℕ) (C : Chain L n), Seed d p a C ∧
      0 ≤ a ∧ internal τ a = 0 ∧ Even (j + a none) := by
  by_cases k : Even j
  · exact ⟨0,0,_,scalar d p,le_rfl,map_zero _,by simpa using k⟩
  have t : p.score (centre τ 1) = 0 := by simp [h.score]
  obtain ⟨C,v⟩ := s₀.horizontal_seed (centre_none τ 1) u t h.dominant.2
  refine ⟨centre τ 1,1,C,v,Serre.piece_nonneg (s₀.support.occurs u),internal_centre _ _,?_⟩
  rw [Int.even_iff] at k ⊢
  rw [centre_none]
  omega

end Spectrum

theorem even_coordinates (k : Even (a none)) (l : ∀ i, Even (internal τ a i)) :
    ∀ i, Even (a i) := by
  rintro (_|i)
  · exact k
  have g : Even (a none * τ i - a (some i)) := l i
  have q := (k.mul_right (τ i)).sub g
  simpa using q

end QINilpotent.PaperII.Higher
