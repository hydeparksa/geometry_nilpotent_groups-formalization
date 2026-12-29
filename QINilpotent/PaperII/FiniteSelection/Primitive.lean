module

public import QINilpotent.PaperII.FiniteSelection.Pair
public import QINilpotent.PaperII.FiniteSelection.Spin

/-! The two C₃ cuts. A third layer changes the short-root contribution, and later layers are below the cutoff. -/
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
    {d : Listing (fullGroup H.horizontal) Y μ (Fin 3)}
    {a₀ : Option (Fin 3) → ℤ} {m : Model H W}
    {r₁ r₂ : List (Fin 3)} {a b : Option (Fin 3) → ℤ} {o l : (Fin 3)} {z w : W} {P : Submodule ℝ W}
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem upperC (q : d.matrix = cThree) (h : s₀.present a) (g : 0 < cutC₃.score a) :
    a none ≤ 3 := by
  have u : Support cThree s₀.present := q ▸ s₀.support
  obtain ⟨v,t⟩ := offset_exists (δ := midC (a none)) (midC_none _).symm
  have r := allowedC u (t ▸ h)
  have l : v 2 ≤ 1 := by
    rcases r with rfl|r
    · decide
    exact (show ∀ w ∈ rootsC, w 2 ≤ 1 by decide) v r
  have w : 0 < cutC₃.score (offset (midC (a none)) v) := t ▸ g
  simp [cutC₃,Ramp.score,Fin.sum_univ_three,midC] at w
  omega

theorem selectC₂ (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = cThree)
    (b : s₀.level 1 ≠ ⊥) (v : s₀.level 2 = ⊥) : Selection s₀ cutC₂ factorsC₂ :=
  Block.two ((s₀.rowC1 f q).block cutC₂ (by decide)) ((s₀.rowC2 f q b).block cutC₂ (by decide))
    (fun _ h _ => s₀.limit_of_level v h)

theorem selectC₃ (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = cThree)
    (b : s₀.level 1 ≠ ⊥) (v : s₀.level 2 ≠ ⊥) : Selection s₀ cutC₃ factorsC₃ :=
  Block.three ((s₀.rowC1 f q).block cutC₃ (by decide)) ((s₀.rowC2 f q b).block cutC₃ (by decide))
    ((s₀.rowC3 f q b v).block cutC₃ (by decide)) (fun _ h g => s₀.upperC q h g)

end Spectrum

end QINilpotent.PaperII.Higher
