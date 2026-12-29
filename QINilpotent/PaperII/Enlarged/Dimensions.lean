module

public import QINilpotent.PaperII.Enlarged.Planes

/-! The trace is orthogonal to the retained space and adds one dimension. -/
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

theorem tangent_orth (a : y ∈ d.tangentPlane x) (u v : U) :
    ⟪y,d.lower u (d.lower v x)⟫ = 0 := by
  obtain ⟨s,w,rfl⟩ := d.mem_tangentPlane.mp a
  rw [inner_add_left,real_inner_smul_left,d.top_lower h,d.first_second h,mul_zero,add_zero]

theorem trace_orth (a : y ∈ d.tangentPlane x) (b : OrthonormalBasis I ℝ U) :
    ⟪y,d.shell b x⟫ = 0 := by
  obtain ⟨s,w,rfl⟩ := d.mem_tangentPlane.mp a
  rw [inner_add_left,real_inner_smul_left,d.shell_top h,d.shell_lower h,mul_zero,add_zero]

omit h in
theorem retained_orth (p : ∀ z ∈ d.tangentPlane x, ⟪z,y⟫ = 0)
    (q : ∀ u v, ⟪u,v⟫ = 0 → ⟪d.lower u (d.lower v x),y⟫ = 0) : y ∈ (d.retained x)ᗮ := by
  intro a m
  obtain ⟨z,k,z',m',rfl⟩ := Submodule.mem_sup.mp m
  rw [inner_add_left,p z k,zero_add]
  clear m
  induction m' using Submodule.span_induction with
  | mem z e =>
    obtain ⟨u,v,p,rfl⟩ := e
    exact q u v p
  | zero => rw [inner_zero_left]
  | add _ _ _ _ a g => rw [inner_add_left,a,g,add_zero]
  | smul _ _ _ a => rw [real_inner_smul_left,a,mul_zero]

theorem shell_orth (b : OrthonormalBasis I ℝ U) : d.shell b x ∈ (d.retained x)ᗮ :=
  d.retained_orth (fun _ m => d.trace_orth h m b) fun _ _ a => d.shell_mixed h b a

theorem enlarged_dim (p : 2 < μ (coroot α)) (b : OrthonormalBasis I ℝ U) :
    finrank ℝ (d.enlarged b x) = finrank ℝ (d.tangentPlane x) + 1 := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq (d.tangentPlane x) (ℝ ∙ d.shell b x)
  have he : Disjoint (d.tangentPlane x) (ℝ ∙ d.shell b x) :=
    Submodule.disjoint_span_singleton.mpr (fun m =>
      (inner_self_eq_zero (𝕜 := ℝ)).mp (d.trace_orth h m b))
  rw [he.eq_bot,Submodule.finrank_eq_zero.mpr rfl,add_zero,finrank_span_singleton (d.shell_ne h b p)] at t
  exact t

end Data

end QINilpotent.PaperII.RankOne
