module

public import QINilpotent.PaperII.LightChanges.Compact

/-! The same homological test covers all steps in both matrix models. -/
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
    (d : Data (fullGroup H.horizontal) Z α U) (h : Summit (fullGroup H.horizontal) Z μ x)
include d h

include p
theorem vector_positive (q : μ (coroot α) = 2)
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) : positiveTest H (fullGroup H.horizontal) := by
  by_contra v
  obtain ⟨m,l⟩ := last_exists nz
  obtain ⟨R,a⟩ := Tower.exists_on (f := p.vector) (d := d) (h := h) (g := q) l
    (p.two_or_test d h q v)
  obtain ⟨u,b⟩ := p.unit
  exact v (Tower.both a p.vector_opposite (p.vector_changes d μ) b
    (fun s => p.vector_even R s u) (fun s => p.vector_odd R s b))

theorem quartic_positive (q : μ (coroot α) = 4) (z : d.column x 1 = 0)
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) : positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨m,l⟩ := last_exists nz
  obtain ⟨R,a⟩ := Tower.exists_on (f := p.quartic) (d := d) (h := h) (g := q) l
    (p.compare_four d h q z)
  obtain ⟨u,b⟩ := p.unit
  exact Tower.both a p.quartic_opposite (p.quartic_changes d μ) b
    (fun s => p.quartic_even R s b) (fun s => p.quartic_odd R s b)

end Plane

end QINilpotent.PaperII.LightFrame
