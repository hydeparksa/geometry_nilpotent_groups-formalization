module

public import QINilpotent.PaperII.Enlarged.Projection

/-! Rank of the retained projection on a translated plane. -/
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

noncomputable def translated (b : OrthonormalBasis I ℝ U) (x : V) (u : U) :=
  push (exp (d.lower u)) (d.enlarged b x)

theorem project_twice (x y : V) :
    (d.tangentPlane x).starProjection ((d.retained x).starProjection y) =
      (d.tangentPlane x).starProjection y :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (d.tangent_le_retained x)) y

include h

theorem projected_eq (b : OrthonormalBasis I ℝ U) (u : U) :
    push (d.retained x).starProjection (d.translated b x u) =
    push ((d.retained x).starProjection * exp (d.lower u)) (d.tangentPlane x) := by
  rw [translated,← push_mul]
  refine le_antisymm ?_ (Submodule.map_mono (d.tangent_le_enlarged b x))
  rw [push_le]
  intro y m
  obtain ⟨z,k,t,rfl⟩ := (d.mem_enlarged b).mp m
  refine ⟨z,k,?_⟩
  change _ = (d.retained x).starProjection (exp (d.lower u) _)
  rw [map_add,map_smul,map_add,map_smul,d.retained_shell h b,smul_zero,add_zero]
  rfl

theorem full_projection (b : OrthonormalBasis I ℝ U) (u : U) :
    d.tangentPlane x ≤ push (d.tangentPlane x).starProjection
      (push (d.retained x).starProjection (d.translated b x u)) := by
  rw [d.projected_eq h b,← push_mul]
  intro y m
  obtain ⟨s,v,rfl⟩ := d.mem_tangentPlane.mp m
  refine ⟨s • x + d.lower (v - s • u) x,d.mem_tangentPlane.mpr ⟨s,_,rfl⟩,?_⟩
  change (d.tangentPlane x).starProjection
    ((d.retained x).starProjection (exp (d.lower u) _)) = _
  rw [d.project_twice,map_add,map_smul,map_add,map_smul,d.projected_top h,d.projected_first h,
    map_sub,map_smul,sub_apply,smul_apply,smul_add]
  abel

theorem projected_rank (b : OrthonormalBasis I ℝ U) (u : U) :
    finrank ℝ (push (d.retained x).starProjection (d.translated b x u)) =
      finrank ℝ (d.tangentPlane x) := by
  refine le_antisymm ?_ ((Submodule.finrank_mono (d.full_projection h b u)).trans
    (Submodule.finrank_map_le _ _))
  rw [d.projected_eq h b]
  exact Submodule.finrank_map_le _ _

end Data

end QINilpotent.PaperII.RankOne
