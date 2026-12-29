module

public import QINilpotent.PaperII.FiveFaces.ThreeNodes

/-! Each row records both irreducible modules, the dimensions, and a presentation determining the bracket. -/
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
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}

structure Row (s₀ : Spectrum d m) (h : x ∈ hSpace T μ) (A : Serre.Datum (Option ι))
    (p q : ι → ℕ) (a b : Option ι → ℤ) (r s : ℕ) : Prop where
  diagram : d.matrix = A
  marked : d.label = p
  bracket : s₀.level 1 ≠ ⊥
  first : s₀.HighestModule 0 p
  second : s₀.HighestModule 1 q
  horizontal_dim : finrank ℝ d.face = r
  second_dim : finrank ℝ d.second = s
  presentation : Nonempty (Presentation A a b (d.summit h) d.lowerOn d.pairing)

namespace Listing
omit [DecidableEq ι] [Fintype ι] in
theorem dim_first (d : Listing (fullGroup H.horizontal) Y μ ι) :
    finrank ℝ d.face = finrank ℝ (stratum e (i.comp d.face.subtype) 0) := by
  rw [stratum]
  symm
  exact LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (H.injective h))

end Listing

end QINilpotent.PaperII.Higher
