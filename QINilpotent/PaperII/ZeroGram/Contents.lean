module

public import QINilpotent.PaperII.ZeroGram.Neighbours

/-! Pack the actual non-zero weight table, zero multiplicity and total dimension for a layer. -/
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
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {R₁ : Finset (ι → ℤ)} {N₁ : Finset ι}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

structure Contents (s₀ : Spectrum d m) (n : ℕ) (a : Option ι → ℤ)
    (R : Finset (ι → ℤ)) (k b : ℕ) : Prop where
  degree : a none = (n:ℤ)+1
  table : Profile d.matrix s₀.present a R
  detected : s₀.Detected a
  zero : finrank ℝ (s₀.fibre a) = k
  dimension : finrank ℝ (stratum e (i.comp d.face.subtype) n) = b

theorem contents (p : Profile d.matrix s₀.present a R₁) (g : Neighbours R₁ N₁)
    (u : s₀.Detected a) (l : 0 ∉ R₁) (t : a none = (n:ℤ)+1)
    (r : N₁.card = j) (c : N₁.card + R₁.card = k) : s₀.Contents n a R₁ j k :=
  ⟨t,p,u,(s₀.zero_dimension p g u).trans r,
    (s₀.dimension_on_face n).trans ((s₀.level_dimension p g t u l).trans c)⟩

end Spectrum

end QINilpotent.PaperII.Higher
