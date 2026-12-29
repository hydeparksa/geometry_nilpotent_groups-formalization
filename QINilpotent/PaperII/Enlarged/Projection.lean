module

public import QINilpotent.PaperII.Enlarged.Coordinates

/-! The retained projection kills the translated trace and reads the mixed derivative on the first row. -/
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

theorem retained_exp (u : U) (a : ⟪x,y⟫ = 0) :
    (d.retained x).starProjection (exp (d.lower u) y) =
      (d.retained x).starProjection (y + d.lower u y) := by
  rw [← sub_eq_zero,← map_sub,Submodule.starProjection_apply_eq_zero_iff]
  apply d.retained_orth
  · intro z k
    rw [inner_sub_right,d.tangent_exp h u k,sub_self]
  · intro v w _
    rw [inner_sub_right,d.mixed_exp h v w u a,sub_self]

theorem retained_first (u v : U) :
    (d.retained x).starProjection (exp (d.lower u) (d.lower v x)) =
      d.lower v x + (d.retained x).starProjection (d.lower u (d.lower v x)) := by
  rw [d.retained_exp h u (d.top_lower h v _),map_add,
    Submodule.starProjection_eq_self_iff.mpr (d.tangent_le_retained x (d.tangent_first x v))]

theorem retained_shell (b : OrthonormalBasis I ℝ U) (u : U) :
    (d.retained x).starProjection (exp (d.lower u) (d.shell b x)) = 0 := by
  rw [d.retained_exp h u (d.shell_top h b),map_add,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (d.shell_orth h b),zero_add,
    Submodule.starProjection_apply_eq_zero_iff]
  apply d.retained_orth
  · intro y k
    obtain ⟨s,v,rfl⟩ := d.mem_tangentPlane.mp k
    rw [inner_add_left,real_inner_smul_left,d.top_lower h,mul_zero,zero_add,
      ← ContinuousLinearMap.adjoint_inner_left,d.first_raising h,
      real_inner_smul_left,d.shell_top h,mul_zero]
  · intro v w _
    rw [← ContinuousLinearMap.adjoint_inner_left,d.second_raising h]
    simp only [inner_add_left,real_inner_smul_left,d.shell_lower h,mul_zero,add_zero]

theorem projected_top (u : U) :
    (d.tangentPlane x).starProjection (exp (d.lower u) x) = x + d.lower u x := by
  have t := (d.tangentPlane x).add_mem (d.tangent_top x) (d.tangent_first x u)
  have f : (d.tangentPlane x).starProjection (exp (d.lower u) x - (x + d.lower u x)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr fun _ m => by
      rw [inner_sub_right,d.tangent_exp h u m,sub_self]
  rwa [map_sub,Submodule.starProjection_eq_self_iff.mpr t,sub_eq_zero] at f

theorem projected_first (u v : U) :
    (d.tangentPlane x).starProjection (exp (d.lower u) (d.lower v x)) = d.lower v x := by
  have f : (d.tangentPlane x).starProjection (exp (d.lower u) (d.lower v x) - d.lower v x) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr fun _ m => by
      rw [inner_sub_right,d.tangent_exp h u m,inner_add_right,d.tangent_orth h m,add_zero,sub_self]
  rwa [map_sub,Submodule.starProjection_eq_self_iff.mpr (d.tangent_first x v),sub_eq_zero] at f

end Data

end QINilpotent.PaperII.RankOne
