module

public import QINilpotent.PaperII.ShortLeaves.Graph

/-! Construct a projected leaf for every proper non-zero face satisfying the rank hypothesis. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {K J : ℝ≥0} {g : G} {a : V ≃ₗ[ℝ] V} {U : G ≃* G} {z : H.horizontal.H E}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (d : Loss.System (fullGroup H.horizontal) T Z)

def FaceRank (H : Stratified e D i c) (E : Submodule ℝ V) :=
  Rank (fullGroup H.horizontal) E (H.leafChart E) (leafIncl e i E)

theorem Witness.projected (b : Witness H vol B) (lo : d.row 0 ≠ ⊥) (hi : d.row 0 ≠ ⊤)
    (rank : FaceRank H (d.row 0)) :
    Nonempty (Projected d (H.leaf (d.row 0)) H haar) := by
  let R := d.row 0
  obtain ⟨π,r⟩ := RowLeaves.retraction (H := H) (E := R)
    (projection_limit d.exposed d.torus.toCommuting)
  have w : Retracts H R π := r
  obtain ⟨g,t⟩ := b.slice lo hi
  obtain ⟨_,hf,hu⟩ := b.bilip
  obtain ⟨a,U,h,p,m⟩ := t.choose_rotation d hf
  let f := rotated H R B g U
  have constraints : TestedPlanes d (H.leaf R) haar (H.horizontal.p ∘ f) := m
  obtain ⟨⟨k,l⟩,j⟩ := rotated_lip R g hf hu h
  obtain ⟨⟨_,q⟩,growth,c,n,deg⟩ := w.degree g b.bounded h p l
  obtain ⟨_,v⟩ := H.horizontal.proj_lip
  obtain ⟨s,u,sh,full,graph⟩ := constraints.graph q.locallyLipschitz
    (v.comp l).locallyLipschitz (fun x => (r.horizontal (H.leaf R) H (f x)).symm) rank n deg
  exact ⟨⟨f,π,(H.horizontal.H R).subtype,s,u,r,⟨continuous_subtypeVal,fun _ => rfl⟩,
    ⟨k,l⟩,j,growth,w.bounded g b.bounded h p,sh,full,graph,t.not_parallel π h p⟩⟩

theorem Context.projected (r : Context H vol B) (lo : d.row 0 ≠ ⊥) (hi : d.row 0 ≠ ⊤)
    (rank : FaceRank H (d.row 0)) :
    Nonempty (Projected d (H.leaf (d.row 0)) H haar) := by
  obtain ⟨_,b⟩ := r.translations
  exact b.projected d lo hi rank

end QINilpotent.PaperII.Short
