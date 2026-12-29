module

public import QINilpotent.PaperII.FaceBound.Vanishing

/-! A marked face with these comparison data is proper. With no longer root in the face it is abelian. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Serre.Symmetriser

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
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include f r₀
variable (j₀ : J ⊆ nodes (fullGroup H.horizontal) Y)
    (k₀ : α ∈ J) (p₀ : α ∈ active (fullGroup H.horizontal) Y μ) (t₀ : Trial μ α J ξ)
include j₀ k₀ p₀ t₀

theorem trial_on_set :
    let d := f.on_set r₀ j₀ k₀ p₀
    Trial μ (d.root d.first) (Set.range d.root) ξ := by
  change Trial μ α (Set.range (Subtype.val : J → _)) ξ
  rwa [Subtype.range_val]

theorem trial_commutes (w : ∀ β ∈ J, factor β ≤ factor α) :
    Path.Commutes e i (piece μ J) := by
  classical
  let _ := ((finite_nodes f.toChamber).subset j₀).fintype
  let d := f.on_set r₀ j₀ k₀ p₀
  obtain ⟨W,ng,ip,fd,⟨m⟩⟩ := model_exists f.polar
  obtain ⟨s⟩ := f.spectrum r₀ d m
  rw [← f.on_set_face r₀ j₀ k₀ p₀]
  apply s.vanish_two (f.trial_on_set r₀ j₀ k₀ p₀ t₀)
  rintro (_|b)
  · exact le_rfl
  exact w _ b.property

theorem trial_proper (w : ∀ β ∈ J, factor β ≤ 2 * factor α) :
    piece μ J ≠ ⊤ := by
  classical
  let _ := ((finite_nodes f.toChamber).subset j₀).fintype
  let d := f.on_set r₀ j₀ k₀ p₀
  obtain ⟨W,ng,ip,fd,⟨m⟩⟩ := model_exists f.polar
  obtain ⟨s⟩ := f.spectrum r₀ d m
  have z : stratum e (i.comp d.face.subtype) 2 = ⊥ := by
    apply s.vanish_three (f.trial_on_set r₀ j₀ k₀ p₀ t₀)
    rintro (_|b)
    · linarith [d.scale_pos none]
    exact w _ b.property
  intro u
  have h : d.face = ⊤ := (f.on_set_face r₀ j₀ k₀ p₀).trans u
  obtain ⟨a,b,c,n⟩ := r₀.third
  have k (a) : a ∈ d.face := by rw [h]; trivial
  have q := mem_next_stratum (⟨a,k a⟩ : d.face) (mem_next_stratum (⟨b,k b⟩ : d.face)
    (mem_first_stratum e (i.comp d.face.subtype) ⟨c,k c⟩))
  rw [z] at q
  exact n q

end Frame

end QINilpotent.PaperII.Higher
