module

public import QINilpotent.PaperII.FaceQuotient.FaceMap

/-! The actual face is a graded image for the chosen unit lowerings. -/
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

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
open Serre LieAlgebra.SemiDirectSum
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem place (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B) :
    Nonempty (s₀.FaceMap x) := by
  let _ := ExpChart.lieRing H.smooth
  let _ := ExpChart.lieAlgebra H.smooth
  choose R l q using fun j => RankOne.derivation m (d.lowering j).1.1
  have v (j) : Lifts i (d.lower j) (R j) := l j
  let t := d.placement f (RankOne.generated H) d.lowering v
    (fun j => f.first_relation r₀ (d.node j) (d.lowering j).1)
  let F := m.map.symm.toLinearMap.comp t.project
  have eq (z) : m.map (F z) = t.project z := m.map.apply_symm_apply _
  have onto (n : ℕ) : (layer ℝ d.matrix none ((n:ℤ)+1)).map F = s₀.level n := by
    have e₀ := d.in_words f d.lowering v t n
    rw [words_on_face H] at e₀
    ext z
    rw [s₀.mem_level,← e₀]
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨_,h,(eq _).symm⟩
    rintro ⟨y,h,t⟩
    exact ⟨_,h,m.map.injective ((eq _).trans t)⟩
  refine ⟨⟨F,?_,onto,?_,?_,?_⟩⟩
  · apply m.map.injective
    rw [eq,s₀.on_embed]
    change projl _ (t.hom (gen ℝ d.matrix none)) = _
    rw [t.extra,projl_inl_apply]
  · intro a j z h
    apply s₀.graded_map onto j h
    intro Z
    obtain ⟨C,c,w⟩ := RankOne.derivation m (d.torus.le Z.property)
    rw [eq,← w]
    exact d.image_weight f d.lowering v t (RankOne.generated H) (H := Z) c j ⟨z,h,rfl⟩
  · intro k j z h o
    apply m.map.injective
    rw [eq,projected_step t j h,down,intertwined,eq,← q]
    rfl
  intro u h w b
  apply m.map.injective
  rw [eq,projected_lie t one_pos one_pos h b,s₀.on_product,eq,eq]
  rfl

end Spectrum

end QINilpotent.PaperII.Higher
