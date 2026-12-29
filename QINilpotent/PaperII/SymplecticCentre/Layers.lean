module

public import QINilpotent.PaperII.SymplecticCentre.Loss

/-! The face is proper and has at most one dimension beyond its first layer. -/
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
    {P Q R : V →L[ℝ] V}
namespace Six
variable (d : Six (fullGroup H.horizontal) Y μ α β γ x P Q R) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include d r₀

theorem proper : piece μ {α,β,γ} ≠ ⊤ :=
  d.frame.trial_proper r₀ d.path.subset (mem_insert _ _) d.mark.marked d.test d.bound

theorem layers :
    let E := piece μ {α,β,γ}
    finrank ℝ (stratum e (i.comp E.subtype) 1) ≤ 1 ∧ stratum e (i.comp E.subtype) 2 = ⊥ := by
  classical
  let J := ({α,β,γ} : Set _)
  let _ := ((finite_nodes d.frame.toChamber).subset d.path.subset).fintype
  let a := d.frame.on_set r₀ d.path.subset (mem_insert _ _) d.mark.marked
  obtain ⟨W,ng,ip,fd,⟨m⟩⟩ := model_exists d.frame.polar
  obtain ⟨s⟩ := d.frame.spectrum r₀ a m
  have t := d.frame.trial_on_set r₀ d.path.subset (mem_insert _ _) d.mark.marked d.test
  have w : ∀ j, a.scale j ≤ 2 * a.scale none := by
    rintro (_|b)
    · linarith [a.scale_pos none]
    exact d.bound _ b.property
  have c := a.reaches_three rfl (show Set.range a.root = J from Subtype.range_val) d.path
  dsimp only
  rw [← d.frame.on_set_face r₀ d.path.subset (mem_insert _ _) d.mark.marked]
  exact ⟨s.small t w c,s.vanish_three t w⟩

end Six

end QINilpotent.PaperII.Higher
