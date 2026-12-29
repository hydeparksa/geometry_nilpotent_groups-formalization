module

public import QINilpotent.PaperII.FaceQuotient.Pairing

/-! Identification of the first two levels of the orthogonal model with the actual spaces of the face. -/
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


noncomputable def identification (s₀ : Spectrum d m) : d.face ≃ₗ[ℝ] s₀.level 0 :=
  LinearEquiv.ofBijective ((s₀.embed.comp d.face.subtype).codRestrict _ (fun x =>
    s₀.initial.mpr ⟨x,x.property,rfl⟩)) (by
      constructor
      · intro x y g
        exact Subtype.ext (s₀.embed_injective (congrArg Subtype.val g))
      intro z
      obtain ⟨x,h,t⟩ := s₀.initial.mp z.property
      exact ⟨⟨x,h⟩,Subtype.ext t⟩)

noncomputable def secondMap (s₀ : Spectrum d m) : s₀.level 1 ≃ₗ[ℝ] d.second :=
  LinearEquiv.ofBijective ((m.map.toLinearMap.comp (s₀.level 1).subtype).codRestrict _
    (fun z => s₀.mem_level.mp z.property)) (by
      constructor
      · intro x y g
        exact Subtype.ext (m.map.injective (congrArg Subtype.val g))
      intro u
      exact ⟨⟨m.map.symm u,s₀.mem_level.mpr (by rw [m.map.apply_symm_apply]; exact u.property)⟩,
        Subtype.ext (m.map.apply_symm_apply _)⟩)

namespace FaceMap
variable (p : s₀.FaceMap x)
include p

noncomputable def restrict (n : ℕ) : Part d.matrix ((n:ℤ)+1) →ₗ[ℝ] s₀.level n :=
  (p.map.comp (Part d.matrix ((n:ℤ)+1)).subtype).codRestrict _ (fun u =>
    (p.onto n).le ⟨_,u.property,rfl⟩)

theorem restrict_onto (n : ℕ) : Function.Surjective (p.restrict n) := by
  intro u
  obtain ⟨v,h,e⟩ := (p.onto n).ge u.property
  exact ⟨⟨v,h⟩,Subtype.ext e⟩

noncomputable def first : Part d.matrix 1 →ₗ[ℝ] d.face :=
  s₀.identification.symm.toLinearMap.comp (p.restrict 0)

noncomputable def second : Part d.matrix 2 →ₗ[ℝ] d.second :=
  s₀.secondMap.toLinearMap.comp (p.restrict 1)

theorem first_eq (u : Part d.matrix 1) : s₀.embed (p.first u) = p.map u.val :=
  congrArg Subtype.val (s₀.identification.apply_symm_apply (p.restrict 0 u))

theorem second_eq (u : Part d.matrix 2) : (p.second u).val = m.map (p.map u.val) := rfl

end FaceMap
end Spectrum

end QINilpotent.PaperII.Higher
