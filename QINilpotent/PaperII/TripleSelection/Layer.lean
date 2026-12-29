module

public import QINilpotent.PaperII.TripleSelection.Sums

/-! Each stratum contributes a finite set of real multidegrees with even total internal weight. -/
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

theorem triple_block (h : TripleRow d.matrix p τ) (j : ℤ) :
    ∃ F : Finset (Option (Fin 2) → ℤ), Block s₀ p j F ∧
      ∀ i, Even (internal τ (total F) i) := by
  obtain ⟨R,w,g⟩ := h.positives s₀.support j
  let δ := centre τ j
  have pos (v : Fin 2 → ℤ) : p.score (offset δ v) = v 0 + v 1 := by
    rw [h.score,internal_offset]
  refine ⟨R.image (offset δ),⟨?_,?_⟩,?_⟩
  · intro a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v,m,rfl⟩
      exact ⟨((g v).mp m).1,(pos v).symm ▸ ((g v).mp m).2,(offset_none _ _).trans (centre_none _ _)⟩
    rintro ⟨m,t,k⟩
    obtain ⟨v,rfl⟩ := offset_exists (k.trans (centre_none τ j).symm)
    exact ⟨v,(g v).mpr ⟨m,(pos v) ▸ t⟩,rfl⟩
  · intro a t
    obtain ⟨v,r,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨m,n⟩ := (g v).mp r
    exact h.real s₀.support m (by rintro rfl; simp at n)
  · rw [total,Finset.sum_image (offset_injective δ).injOn,map_sum]
    simpa only [δ,internal_offset] using w

end Spectrum

end QINilpotent.PaperII.Higher
