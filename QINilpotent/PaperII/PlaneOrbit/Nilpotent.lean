module

public import QINilpotent.PaperII.PlaneOrbit.Local

/-! A uniform truncation order from the operator norm of the coroot. -/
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

theorem power_bracket (u : U) (n : ℕ) :
    br (coroot α).val (d.lower u ^ n) = (-(2 * (n:ℝ))) • (d.lower u ^ n) := by
  induction n with
  | zero => simp [br_eq]
  | succ n ih =>
    have t (X Y Z : V →L[ℝ] V) : br X (Y*Z) = br X Y * Z + Y * br X Z := by
      simp only [br_eq,sub_mul,mul_sub,mul_assoc]
      abel
    rw [pow_succ,t,ih,lower_relation d.ne (d.member u),smul_mul_assoc,mul_smul_comm,
      ← add_smul,Nat.cast_succ]
    congr 1
    ring

theorem uniform_nilpotent (u : U) (a : ‖(coroot α).val‖ < (n:ℝ)) : d.lower u ^ n = 0 := by
  by_contra m
  have t := congrArg norm (d.power_bracket u n)
  rw [br_eq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)] at t
  have r := (norm_sub_le ((coroot α).val * d.lower u ^ n)
    (d.lower u ^ n * (coroot α).val)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  rw [t] at r
  nlinarith [mul_pos (sub_pos.mpr a) (norm_pos_iff.mpr m)]

theorem truncate (a : ‖(coroot α).val‖ < (n:ℝ)) (u : U) :
    exp (d.lower u) = ∑ k ∈ Finset.range n, (k.factorial:ℝ)⁻¹ • (d.lower u ^ k) := by
  rw [exp_eq_tsum ℝ]
  apply tsum_eq_sum
  intro k m
  rw [Finset.mem_range,not_lt] at m
  rw [d.uniform_nilpotent u (a.trans_le (by exact_mod_cast m)),smul_zero]

end Data

end QINilpotent.PaperII.RankOne
