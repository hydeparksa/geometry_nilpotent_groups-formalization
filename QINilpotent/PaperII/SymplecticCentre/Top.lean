module

public import QINilpotent.PaperII.SymplecticCentre.Layers

/-! Only the bottom weight can bracket non-trivially with the highest vector. -/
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

theorem brackets :
    e.ad (i x) (i (P x)) = 0 ∧ e.ad (i x) (i (Q (P x))) = 0 ∧
    e.ad (i x) (i (R (Q (P x)))) = 0 ∧ e.ad (i x) (i (Q (R (Q (P x))))) = 0 := by
  have a := d.frame.first_relation r₀ d.path.left d.one.1
  have b := Path.derivative d.two.1.1 a
  rw [d.Qdown0,map_zero,map_zero,zero_apply,zero_add] at b
  have c := Path.derivative d.three.1.1 b
  rw [d.Rdown0,map_zero,map_zero,zero_apply,zero_add] at c
  have t := Path.derivative d.two.1.1 c
  rw [d.Qdown0,map_zero,map_zero,zero_apply,zero_add] at t
  exact ⟨a,b,c,t⟩

theorem commute (z : e.ad (i x) (i (P (Q (R (Q (P x)))))) = 0) :
    Path.Commutes e i (piece μ {α,β,γ}) := by
  obtain ⟨a,b,c,t⟩ := d.brackets r₀
  have h : piece μ {α,β,γ} ≤ Path.central e i x := by
    rw [d.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact ExpChart.ad_self H.smooth _
    · exact a
    · exact b
    · exact c
    · exact t
    exact z
  apply Path.from_top d.frame.toGenerated d.path.subset
  intro y m w p
  obtain ⟨s,rfl⟩ := d.frame.scalar m
  change e.ad (i (s • x)) (i w) = 0
  have g : e.ad (i x) (i w) = 0 := h p
  rw [map_smul,map_smul,smul_apply,g,smul_zero]

end Six

end QINilpotent.PaperII.Higher
