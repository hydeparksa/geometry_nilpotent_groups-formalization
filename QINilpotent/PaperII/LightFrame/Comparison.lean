module

public import QINilpotent.PaperII.LightFrame.Models

/-! The rank-one data now give actual comparisons in every degree up to the last surviving Carnot stratum. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Filter Topology Metric Variation Adapted MatrixGroup Roots
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral WallVolume
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    [DecidableEq I] {σ₀ : Signs ℝ I} {τ ι : I}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane σ₀ τ ι U) (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

theorem compare_two (q : μ (coroot α) = 2) (z : d.column x 2 = 0) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.Comparison (p.vector.input d h q) := by
  intro chart algebra
  exact Witt.vector p.signature p.apart (p.vector.spans d h q) (p.vector.compatible d h q)
    (p.vector.kills d h q (n := 1) z)

theorem two_or_test [FiniteDimensional ℝ U] (q : μ (coroot α) = 2)
    (m : ¬ positiveTest H (fullGroup H.horizontal)) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.Comparison (p.vector.input d h q) := by
  apply p.compare_two d h q
  exact by_contra fun a => m (d.longer h (l := 2) le_rfl a (by rw [q]; norm_num))

theorem compare_four (q : μ (coroot α) = 4) (z : d.column x 1 = 0) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.Comparison (p.quartic.input d h q) := by
  intro chart algebra
  exact Witt.symmetric p.signature p.apart (p.quartic.spans d h q) (p.quartic.compatible d h q)
    (p.quartic.kills d h q (n := 0) z)

end Plane

end QINilpotent.PaperII.LightFrame
