module

public import QINilpotent.PaperII.FiniteSelection.Four

/-! In type A₂ only two positive weights in each of the first two layers clear the threshold. -/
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
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem upperA (q : d.matrix = aTwo) (h : s₀.present a) (g : 0 < cutA.score a) :
    a none ≤ 2 := by
  have u : Support aTwo s₀.present := q ▸ s₀.support
  obtain ⟨v,t⟩ := offset_exists (δ := midA (a none)) (midA_none _).symm
  have r := allowedA u (t ▸ h)
  have l : v 1 ≤ 1 := by
    rcases r with rfl|r
    · decide
    exact (show ∀ w ∈ rootsA, w 1 ≤ 1 by decide) v r
  have w : 0 < cutA.score (offset (midA (a none)) v) := t ▸ g
  simp [cutA,Ramp.score,Fin.sum_univ_two,midA] at w
  omega

theorem selectA (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = aTwo)
    (b : s₀.level 1 ≠ ⊥) : Selection s₀ cutA factorsA :=
  Block.two ((s₀.rowA1 f q).block cutA (by decide)) ((s₀.rowA2 f q b).block cutA (by decide))
    (fun _ h g => s₀.upperA q h g)

end Spectrum

end QINilpotent.PaperII.Higher
