module

public import QINilpotent.PaperII.SecondLevel.Raise

/-! The three levels are mutually orthogonal. Off-diagonal second derivatives detect every direction. -/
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

theorem top_lower (u : U) (y : V) : ⟪x,d.lower u y⟫ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left,d.kills h,inner_zero_left]

theorem first_second (w u v : U) : ⟪d.lower w x,d.lower u (d.lower v x)⟫ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left,d.first_raising h,real_inner_smul_left,
    d.top_lower h,mul_zero]

theorem lowerOne_injective (p : 0 < μ (coroot α)) : Function.Injective (d.lowerOne x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u e
  have a := d.first_inner h u u
  rw [← d.lowerOne_apply,e,inner_zero_left] at a
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((mul_eq_zero.mp a.symm).resolve_right p.ne')

theorem shell_top (b : OrthonormalBasis I ℝ U) : ⟪x,d.shell b x⟫ = 0 := by
  simp only [shell,inner_sum,d.top_lower h,Finset.sum_const_zero]

theorem shell_lower (b : OrthonormalBasis I ℝ U) (u : U) : ⟪d.lower u x,d.shell b x⟫ = 0 := by
  simp only [shell,inner_sum,d.first_second h,Finset.sum_const_zero]

theorem shell_mixed (b : OrthonormalBasis I ℝ U) (a : ⟪u,v⟫ = 0) :
    ⟪d.lower u (d.lower v x),d.shell b x⟫ = 0 := by
  rw [real_inner_comm,← ContinuousLinearMap.adjoint_inner_left,d.shell_raising h b,
    real_inner_smul_left,d.first_inner h,a,zero_mul,mul_zero]

theorem shell_ne (b : OrthonormalBasis I ℝ U) (p : 2 < μ (coroot α)) : d.shell b x ≠ 0 := by
  obtain ⟨u,n⟩ := d.parameter
  intro e
  have a := d.shell_raising h b u
  rw [e,map_zero] at a
  have q : 0 < μ (coroot α) - 2 + Fintype.card I := add_pos_of_pos_of_nonneg (by linarith)
    (Nat.cast_nonneg _)
  have f := (smul_eq_zero.mp a.symm).resolve_left (by positivity)
  have z := d.lowerOne_injective h (by linarith) (show d.lowerOne x u = d.lowerOne x 0 by
    rw [map_zero]; exact f)
  simp [z] at n

end Data

end QINilpotent.PaperII.RankOne
