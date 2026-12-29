module

public import QINilpotent.PaperII.TraceAxes.Axes

/-! First differences of opposite raising translates recover the tangent directions. One second difference recovers the top. -/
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

theorem trace_translate (b : OrthonormalBasis I ℝ U) (u : U) :
    exp ((d.lower u)†) (d.shell b x) =
      d.shell b x + (2 * (μ (coroot α) - 2 + Fintype.card I)) • d.lower u x +
        ((μ (coroot α) - 2 + Fintype.card I) * ⟪u,u⟫ * μ (coroot α)) • x := by
  have t : ((d.lower u)†) (((d.lower u)†) (((d.lower u)†) (d.shell b x))) = 0 := by
    rw [d.shell_raising h b,map_smul,d.first_raising h,map_smul,map_smul,d.kills h,
      smul_zero,smul_zero]
  rw [exp_two t,d.shell_raising h b,map_smul,d.first_raising h]
  module

theorem axes_span (b : OrthonormalBasis I ℝ U) (p : 2 < μ (coroot α)) :
    Submodule.span ℝ (axes M (d.tangentPlane x) (d.enlarged b x)) = d.enlarged b x := by
  let N := Submodule.span ℝ (axes M (d.tangentPlane x) (d.enlarged b x))
  let C := μ (coroot α) - 2 + Fintype.card I
  have c : 0 < C := add_pos_of_pos_of_nonneg (sub_pos.mpr p) (Nat.cast_nonneg _)
  have f (u : U) : d.shell b x + (2*C) • d.lower u x + (C * ⟪u,u⟫ * μ (coroot α)) • x ∈ N :=
    d.trace_translate h b u ▸ Submodule.subset_span (d.trace_axis h b u)
  have g : d.shell b x ∈ N := by simpa using f 0
  have l (u : U) : d.lower u x ∈ N := by
    have t := N.sub_mem (f u) (f (-u))
    rw [map_neg,_root_.neg_apply,inner_neg_left,inner_neg_right,neg_neg,smul_neg,add_sub_add_right_eq_sub,
      add_sub_add_left_eq_sub,sub_neg_eq_add,← two_smul ℝ] at t
    exact (N.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp t |>
      (N.smul_mem_iff (by positivity : 2*C ≠ 0)).mp
  obtain ⟨u,n⟩ := d.parameter
  have z := N.sub_mem (f u) (N.add_mem g (N.smul_mem (2*C) (l u)))
  rw [add_sub_cancel_left,real_inner_self_eq_norm_sq,n,one_pow,mul_one] at z
  have a : x ∈ N := (N.smul_mem_iff (mul_pos c (show 0 < μ (coroot α) by linarith)).ne').mp z
  refine le_antisymm (Submodule.span_le.mpr fun _ m => m.1) ?_
  intro y m
  obtain ⟨z,k,t,rfl⟩ := (d.mem_enlarged b).mp m
  obtain ⟨s,v,rfl⟩ := d.mem_tangentPlane.mp k
  exact N.add_mem (N.add_mem (N.smul_mem s a) (l v)) (N.smul_mem t g)

end Data

end QINilpotent.PaperII.RankOne
