module

public import QINilpotent.PaperII.FaceImage.Layers

/-! Passing to a face commutes with the identification by Lie words. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {i : V →ₗ[ℝ] L}
    {P : ι → V →L[ℝ] V} {R : ι → LieDerivation ℝ L L}
namespace Listing
variable (d : Listing M D μ ι)
variable [DecidableEq ι] (f : Frame M D μ x) (u : ∀ j, UnitLowering M (d.root j) (P j))
    (v : ∀ j, Lifts i (P j) (R j)) (t : Serre.Placement d.matrix (i x) R)
include f u v t

theorem in_words (n : ℕ) :
    t.image (n+1 : ℤ) = RealLayers.words (i.comp d.face.subtype).range n := by
  apply le_antisymm
  · apply image_in_words
    · exact ⟨⟨x,start_le _ _ f.top⟩,rfl⟩
    rintro j _ ⟨z,rfl⟩
    have m : P j z ∈ d.face := preserves (μ := μ) (AddSubmonoid.subset_closure
      (show d.root j ∈ Set.range d.root from ⟨j,rfl⟩)) (u j).1 _ z.property
    exact ⟨⟨_,m⟩,(v j _).symm⟩
  apply words_in_image
  rintro _ ⟨y,rfl⟩
  exact d.horizontal_image f u v t y.property

end Listing

end QINilpotent.PaperII.Higher
