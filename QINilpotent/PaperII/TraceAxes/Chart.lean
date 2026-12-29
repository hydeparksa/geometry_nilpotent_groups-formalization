module

public import QINilpotent.PaperII.TraceAxes.Span

/-! Geometric and analytic chart hypotheses for the enlarged plane. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace PlaneTest
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
variable {F E : Submodule ℝ V} {s t : ℝ}

include h

theorem enlarged_chart [FiniteDimensional ℝ U] (p : 2 < μ (coroot α)) (a : 1 < finrank ℝ U)
    (b : OrthonormalBasis I ℝ U) :
    PlaneTest.Chart M (d.enlarged b x) (d.tangentPlane x) (d.retained x).starProjection
      (fun u => exp (d.lower u)) where
  continuous := continuous_iff_continuousAt.mpr fun u =>
    ((exp_analytic _).comp (d.lower.toContinuousLinearMap.analyticAt u)).continuousAt
  generic _ m := d.generic_enlarged h (by linarith) b m
  rank u := d.projected_rank h b u
  identify _ _ m := d.identify h p a b m
  retains := ContinuousLinearMap.ext fun z => Subtype.ext (d.project_twice x z)

end Data

end QINilpotent.PaperII.RankOne
