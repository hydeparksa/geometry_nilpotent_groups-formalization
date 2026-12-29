module

public import QINilpotent.PaperII.Enlarged.Identify

/-! All raising operators preserve the enlarged plane. -/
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

include d

theorem raising_rep (m : X ∈ raising M D) : ∃ u, (d.lower u)† = X := by
  induction m using raising_induction with
  | mem β p X a => exact d.upper_eq a p
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | add X Y _ _ g k =>
    obtain ⟨u,rfl⟩ := g
    obtain ⟨v,rfl⟩ := k
    exact ⟨u+v,by rw [map_add,map_add]⟩

theorem lowering_rep (m : X ∈ lowering M D) : ∃ u, d.lower u = X := by
  obtain ⟨u,t⟩ := d.raising_rep (d.torus.adj_lowering d.closed d.polar m)
  exact ⟨u,ContinuousLinearMap.adjoint.injective t⟩

include h

theorem raising_into (b : OrthonormalBasis I ℝ U) (m : X ∈ raising M D)
    (a : y ∈ d.enlarged b x) : X y ∈ d.tangentPlane x := by
  obtain ⟨u,rfl⟩ := d.raising_rep m
  obtain ⟨z,k,t,rfl⟩ := (d.mem_enlarged b).mp a
  obtain ⟨s,v,rfl⟩ := d.mem_tangentPlane.mp k
  rw [map_add,map_add,map_smul,map_smul,d.kills h,d.first_raising h,d.shell_raising h b,
    smul_zero,zero_add]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (d.tangent_top x))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (d.tangent_first x u)))

theorem positive_enlarged (b : OrthonormalBasis I ℝ U) (m : X ∈ raising M D) :
    push (exp X) (d.enlarged b x) = d.enlarged b x :=
  push_eq (d.closed.exp_mem (raising_le _ _ m))
    (preserves_exp (fun _ a => d.tangent_le_enlarged b x (d.raising_into h b m a)))

end Data

end QINilpotent.PaperII.RankOne
