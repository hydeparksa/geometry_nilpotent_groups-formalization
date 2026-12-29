module

public import QINilpotent.PaperII.LargeCycle.Axes

/-! The commutator has a positive eigenvalue on the highest line. It interchanges the auxiliary directions with two negative coefficients. -/
@[expose] public section
namespace QINilpotent.PaperII.LargeMatrix
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images
open Spherical
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w z : V} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s a b : ℝ}
variable (d : Large M Y μ α x J t)

theorem on_bottom : (image d x).val (insertV M (J x)) =
    (t*(μ (coroot α)-4)) • line M - t • axis d := by
  rw [image_apply]
  apply coords <;> simp [line,axis,lower_val,insertV_apply,d.top_bottom,d.paired_moment]

theorem reverse : (image d (J x)).val (insertV M x) =
    (t*(μ (coroot α)-4)) • line M + t • axis d := by
  rw [image_apply]
  apply coords
  · simp [line,axis,insertV_apply,d.rev.pair_symm (J x) x,d.top_bottom]
  · simp [line,axis,lower_val,insertV_apply,d.rev.r_swap d.closed d.polar x (J x),d.paired_moment]
  simp [line,axis,insertV_apply]

theorem cycle_line : (cycle d).val (line M) = -(2*t) • axis d := by
  rw [cycle,lie_apply,on_line,on_line,on_bottom,reverse]
  module

theorem cycle_axis : (cycle d).val (axis d) =
    -(2*μ (coroot α)*(t*(μ (coroot α)-4))) • line M := by
  rw [cycle,lie_apply,top_axis,bottom_axis,map_neg,map_smul,map_smul,on_bottom,reverse]
  module

theorem cycle_top : (cycle d).val (insertV M x) =
    (t*(μ (coroot α)-4)+t*μ (coroot α)) • insertV M x := by
  rw [cycle,lie_apply,on_top,map_zero,sub_zero,reverse,map_add,map_smul,map_smul,
    on_line,top_axis]
  module

end QINilpotent.PaperII.LargeMatrix
