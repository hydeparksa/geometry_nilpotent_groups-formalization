module

public import QINilpotent.PaperII.Enlarged.Graph

/-! Reading the parameter from the first row of the projected graph. -/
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

theorem projected_row (b : OrthonormalBasis I ℝ U) (v : U)
    (m : y ∈ push (d.retained x).starProjection (d.translated b x u))
    (q : (d.tangentPlane x).starProjection y = d.lower v x) :
    y = (d.retained x).starProjection (exp (d.lower u) (d.lower v x)) := by
  rw [d.projected_eq h b] at m
  obtain ⟨z,k,rfl⟩ := m
  change (d.tangentPlane x).starProjection
    ((d.retained x).starProjection (exp (d.lower u) z)) = _ at q
  rw [d.project_twice] at q
  obtain ⟨s,w,rfl⟩ := d.mem_tangentPlane.mp k
  rw [map_add,map_smul,map_add,map_smul,d.projected_top h,d.projected_first h] at q
  have a := congrArg (fun y => ⟪x,y⟫) q
  simp only [inner_add_right,real_inner_smul_right,d.top_lower h,real_inner_self_eq_norm_sq,
    h.unit,one_pow,add_zero,mul_one] at a
  rw [a,zero_smul,zero_add] at q
  rw [a,zero_smul,zero_add,q]
  rfl

theorem identify [FiniteDimensional ℝ U] (p : 2 < μ (coroot α)) (a : 1 < finrank ℝ U)
    (b : OrthonormalBasis I ℝ U)
    (q : push (d.retained x).starProjection (d.translated b x u) ≤
      push (d.retained x).starProjection (d.translated b x v)) : u = v := by
  by_contra n
  obtain ⟨w,z,t⟩ := d.detects h p a (sub_ne_zero.mpr n)
  have m : (d.retained x).starProjection (exp (d.lower u) (d.lower w x)) ∈
      push (d.retained x).starProjection (d.translated b x u) := by
    rw [d.projected_eq h b]
    exact ⟨_,d.tangent_first x w,rfl⟩
  have f := d.projected_row h b w (q m) (by rw [d.project_twice,d.projected_first h])
  rw [d.retained_first h,d.retained_first h,add_right_inj,← sub_eq_zero,← map_sub,
    ← sub_apply,← map_sub,Submodule.starProjection_eq_self_iff.mpr (d.retained_mixed x z)] at f
  exact t f

end Data

end QINilpotent.PaperII.RankOne
