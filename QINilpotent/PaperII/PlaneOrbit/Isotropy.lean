module

public import QINilpotent.PaperII.PlaneOrbit.Positive

/-! Chamber symmetries and neutral exponentials preserve the enlarged plane. -/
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

theorem chamber_enlarged (b : OrthonormalBasis I ℝ U) (m : A ∈ operators (Mstar M D)) :
    push A (d.enlarged b x) = d.enlarged b x := by
  refine push_eq (mem_K.mp (mem_Mstar.mp m).1.orthogonal).1 ?_
  intro y a
  obtain ⟨z,k,t,rfl⟩ := (d.mem_enlarged b).mp a
  obtain ⟨s,v,rfl⟩ := d.mem_tangentPlane.mp k
  rw [map_add,map_smul,map_add,map_smul,d.shell_change b m,d.cross m]
  have z := d.tangent_le_enlarged b x
  have p := z (d.tangent_top x)
  have q := z (d.tangent_first x (d.change A v))
  have r := d.enlarged_shell b x
  rcases h.sign m with e|e
  · rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ p) q)
      (Submodule.smul_mem _ _ r)
  · have l : d.shell b (-x) = -d.shell b x := by simp [shell]
    rw [e,l,map_neg]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.neg_mem _ p)) (Submodule.neg_mem _ q))
      (Submodule.smul_mem _ _ (Submodule.neg_mem _ r))

theorem diagonal_enlarged (b : OrthonormalBasis I ℝ U) (H : T) :
    H.val ∈ preserving (d.enlarged b x) := by
  intro y a
  obtain ⟨z,k,t,rfl⟩ := (d.mem_enlarged b).mp a
  obtain ⟨s,v,rfl⟩ := d.mem_tangentPlane.mp k
  have f : d.shell b x ∈ hSpace T (μ + -α + -α) :=
    Submodule.sum_mem _ fun j _ => root_shift (d.member _) (root_shift (d.member _) h.top)
  rw [map_add,map_smul,map_add,map_smul,mem_hSpace.mp h.top H,mem_hSpace.mp f H,
    mem_hSpace.mp (root_shift (d.member v) h.top) H,smul_smul,smul_smul]
  have r := d.tangent_le_enlarged b x
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (r (d.tangent_top x)))
    (Submodule.smul_mem _ _ (r (d.tangent_first x v))))
    (Submodule.smul_mem _ _ (d.enlarged_shell b x))

theorem neutral_enlarged (b : OrthonormalBasis I ℝ U) (m : X ∈ rootSpace M T 0) :
    push (exp X) (d.enlarged b x) = d.enlarged b x := by
  obtain ⟨H,Y,k,p⟩ := split_neutral d.torus d.closed d.polar m
  have n : exp Y ∈ operators (Mstar M D) := by
    rw [exp_as_flow]
    exact connected_chamber d.closed D (connected_flow d.closed ⟨Y,k⟩ 1)
  rw [p,push_mul,d.chamber_enlarged h b n,exp_as_flow,push_flow (d.diagonal_enlarged h b H)]

end Data

end QINilpotent.PaperII.RankOne
