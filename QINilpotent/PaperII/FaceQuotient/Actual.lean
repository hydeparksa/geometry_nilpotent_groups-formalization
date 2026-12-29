module

public import QINilpotent.PaperII.FaceQuotient.Identify

/-! The prescribed abstract presentation realises the original bracket, with the original horizontal generators. -/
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
open Serre
namespace Spectrum
variable {s₀ : Spectrum d m} {v₁ v₂ : Positive ℝ d.matrix}
    {k₁ : ℤ}

namespace FaceMap
variable (p : s₀.FaceMap x)
include p

noncomputable def actual (h : x ∈ hSpace T μ) (g : s₀.FaithfulOff 1 a)
    (k : s₀.FaithfulOff 2 b) :
    Presentation d.matrix a b (d.summit h) d.lowerOn d.pairing where
  first := p.first
  second := p.second
  top := by
    apply Subtype.ext
    apply s₀.embed_injective
    rw [p.first_eq]
    exact p.top
  lower i w := by
    apply Subtype.ext
    apply s₀.embed_injective
    rw [p.first_eq]
    change p.map ⁅gen ℝ d.matrix (some i),w.val⁆ = s₀.embed (d.lower i (p.first w))
    rw [p.action one_pos w.property,← s₀.on_first (d.lowering i).1.1,p.first_eq]
    rfl
  bracket u v := by
    apply Subtype.ext
    rw [p.second_eq,d.pairing_val,← s₀.on_embed,← s₀.on_embed (p.first v),p.first_eq,p.first_eq]
    change m.map (p.map ⁅u.val,v.val⁆) = _
    rw [p.bracket u.property v.property,s₀.on_product]
  first_onto := s₀.identification.symm.surjective.comp (p.restrict_onto 0)
  second_onto := s₀.secondMap.surjective.comp (p.restrict_onto 1)
  first_kernel u := by
    rw [← p.kernel g u.property,← p.first_eq]
    exact ⟨fun t => by rw [t]; exact map_zero _,
      fun t => Subtype.ext (s₀.embed_injective (t.trans (map_zero _).symm))⟩
  second_kernel u := by
    rw [← p.kernel k u.property]
    constructor
    · intro l
      apply m.map.injective
      rw [← p.second_eq,l,map_zero]; rfl
    intro l
    apply Subtype.ext
    rw [p.second_eq,l,map_zero]; rfl

end FaceMap
end Spectrum

end QINilpotent.PaperII.Higher
