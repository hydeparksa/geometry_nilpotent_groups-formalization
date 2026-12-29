module

public import QINilpotent.PaperII.LightChanges.Border
public import QINilpotent.PaperII.LightChanges.Adjoint

/-! The two compact actions preserve both ends of the string, transform lowerings by the prescribed isometries, and preserve the trace pairing. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Filter Topology Metric Variation Adapted MatrixGroup Roots
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral WallVolume
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane s t i U)
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i₀ : V →ₗ[ℝ] L} {D : Dilations G} {c m : ℕ}
    {H : Stratified e D i₀ c} [FiniteDimensional ℝ L]
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    {T : Submodule ℝ (V →L[ℝ] V)} {Z : T} {μ α : T →ₗ[ℝ] ℝ} {x : V}
    (d : Data (fullGroup H.horizontal) Z α U)

theorem vector_changes (μ : T →ₗ[ℝ] ℝ) :
    Tower.Changes p.vector d μ (s.block (ray t i (-1))) := by
  intro X m
  let w := stdOrthonormalBasis ℝ U
  have inv := p.inverse w (d.change X) (d.isometry m.chamber)
  refine ⟨conjugate (border_one inv),⟨?_,?_,conjugate_trace _⟩,?_⟩
  · change conjugate _ (s.block (ray t i 1)) = s.block _
    rw [conjugate_block inv,p.extend_ray]
  · intro u
    change conjugate _ (pad (s.wedge (p.E u) (ray t i (-1)))) =
      pad (s.wedge (p.E (d.change X u)) (ray t i (-1)))
    rw [conjugate_pad inv,conjugate_wedge inv,p.extend_space,p.extend_ray]
  rw [conjugate_block inv,p.extend_ray]

theorem quartic_changes (μ : T →ₗ[ℝ] ℝ) :
    Tower.Changes p.quartic d μ (s.tensor (ray t i (-1)) (ray t i (-1))) := by
  intro X m
  let w := stdOrthonormalBasis ℝ U
  have inv := p.inverse w (d.change X) (d.isometry m.chamber)
  refine ⟨conjugate inv,⟨?_,?_,conjugate_trace _⟩,?_⟩
  · change conjugate _ (s.tensor (ray t i 1) (ray t i 1)) = s.tensor _ _
    rw [conjugate_tensor,p.extend_ray]
  · intro u
    change conjugate _ (s.wedge (p.E u) (ray t i (-1))) =
      s.wedge (p.E (d.change X u)) (ray t i (-1))
    rw [conjugate_wedge,p.extend_space,p.extend_ray]
  rw [conjugate_tensor,p.extend_ray]

end Plane

end QINilpotent.PaperII.LightFrame
