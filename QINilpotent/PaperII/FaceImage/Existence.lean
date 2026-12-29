module

public import QINilpotent.PaperII.FaceImage.Spectrum

/-! The actual derivations provided by the word model give a spectrum on every marked face. -/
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
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include f r₀

theorem spectrum (d : Listing (fullGroup H.horizontal) Y μ ι) (m : Model H W) :
    Nonempty (Spectrum d m) := by
  let _ := ExpChart.lieRing H.smooth
  let _ := ExpChart.lieAlgebra H.smooth
  choose P g using fun j => Strings.unit_exists (d.node j).1
  choose R l _ using fun j => RankOne.derivation m (g j).1.1
  have v (j) : Lifts i (P j) (R j) := l j
  have t := d.placement f (RankOne.generated H) g v
    (fun j => f.first_relation r₀ (d.node j) (g j).1)
  refine ⟨⟨t.piece,?_,fun _ h => t.occurs h,fun _ h a => t.one_dimensional d.symmetriser h a,
    fun _ _ _ l q a b p z => t.backward d.symmetriser l q a b p z,?_⟩⟩
  · intro n N
    rw [← words_on_face H,← d.in_words f g v t]
    refine ⟨fun h a eq _ z k => h ?_,fun h => t.image_le h⟩
    rw [← eq]
    exact t.falls k
  intro a k z h Z
  obtain ⟨C,c,w⟩ := RankOne.derivation m (f.torus.le Z.property)
  rw [← w]
  exact d.image_weight f g v t (RankOne.generated H) (H := Z) c k h

end Frame

end QINilpotent.PaperII.Higher
