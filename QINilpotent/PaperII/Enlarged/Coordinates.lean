module

public import QINilpotent.PaperII.Enlarged.Taylor

/-! Under a lowering exponential only the top line contributes a new first component. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace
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

theorem exp_top (u : U) (y : V) : ⟪x,exp (d.lower u) y⟫ = ⟪x,y⟫ := by
  rw [exp_raising (X := d.lower u) (by rw [d.kills h,map_zero,map_zero]),
    d.kills h,map_zero,inner_zero_left,add_zero,mul_zero,add_zero]

theorem exp_first (u v : U) (y : V) :
    ⟪d.lower u x,exp (d.lower v) y⟫ = ⟪d.lower u x,y⟫ + ⟪d.lower u x,d.lower v y⟫ := by
  have t : ((d.lower v)†) (((d.lower v)†) (d.lower u x)) = 0 := by
    rw [d.first_raising h,map_smul,d.kills h,smul_zero]
  rw [exp_raising (X := d.lower v) (by rw [t,map_zero]),t,inner_zero_left,mul_zero,add_zero,
    ContinuousLinearMap.adjoint_inner_left]

theorem tangent_exp (u : U) (a : y ∈ d.tangentPlane x) (z : V) :
    ⟪y,exp (d.lower u) z⟫ = ⟪y,z + d.lower u z⟫ := by
  obtain ⟨s,v,rfl⟩ := d.mem_tangentPlane.mp a
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,d.exp_top h,
    d.exp_first h,inner_add_right,inner_add_right,d.top_lower h,add_zero]

theorem mixed_exp (u v w : U) (a : ⟪x,y⟫ = 0) :
    ⟪d.lower u (d.lower v x),exp (d.lower w) y⟫ =
      ⟪d.lower u (d.lower v x),y + d.lower w y⟫ := by
  let A := (d.lower w)†
  have t : ∃ c : ℝ, A (A (d.lower u (d.lower v x))) = c • x := by
    simp only [A,d.second_raising h,map_add,map_smul,d.first_raising h,smul_smul,← add_smul]
    exact ⟨_,rfl⟩
  obtain ⟨c,e⟩ := t
  unfold A at e
  have z : ((d.lower w)†) (((d.lower w)†) (((d.lower w)†) (d.lower u (d.lower v x)))) = 0 := by
    rw [e,map_smul,d.kills h,smul_zero]
  rw [exp_raising z,e,real_inner_smul_left,a,mul_zero,mul_zero,add_zero,
    ContinuousLinearMap.adjoint_inner_left,inner_add_right]

end Data

end QINilpotent.PaperII.RankOne
