module

public import QINilpotent.PaperII.Enlarged.Flat

/-! The only exponential expansion needed for projected vectors has order two. -/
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

theorem exp_two (a : X (X (X y)) = 0) :
    exp X y = y + X y + (2:ℝ)⁻¹ • X (X y) := by
  let f := ContinuousLinearMap.apply ℝ V y
  have t := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X).map f f.continuous
  simp only [Function.comp_def,NormedSpace.expSeries_apply_eq,map_smul] at t
  have z : (X^3) y = 0 := by
    rw [pow_succ,pow_two,mul_apply_eq_comp,mul_apply_eq_comp,a]
  have r : exp X y =
      ∑ n ∈ Finset.range 3, (n.factorial:ℝ)⁻¹ • f (X^n) := by
    refine t.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun n k => ?_)
    rw [Finset.mem_range,not_lt] at k
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' k
    rw [pow_add]
    change _ • (X^m * X^3) y = 0
    rw [mul_apply_eq_comp,z,map_zero,smul_zero]
  rw [r]
  norm_num [Finset.sum_range_succ,f,Nat.factorial,pow_two,mul_apply_eq_comp]

theorem exp_raising (a : (X†) ((X†) ((X†) y)) = 0) (x : V) :
    ⟪y,exp X x⟫ = ⟪y,x⟫ + ⟪(X†) y,x⟫ + (2:ℝ)⁻¹ * ⟪(X†) ((X†) y),x⟫ := by
  have t : (exp X)† = exp (X†) := by simpa [flow] using adj_flow X 1
  rw [← ContinuousLinearMap.adjoint_inner_left,t,exp_two a,
    inner_add_left,inner_add_left,real_inner_smul_left]

end Data

end QINilpotent.PaperII.RankOne
