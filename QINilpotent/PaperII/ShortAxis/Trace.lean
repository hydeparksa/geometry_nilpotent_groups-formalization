module

public import QINilpotent.PaperII.ShortAxis.Pair
public import QINilpotent.PaperII.ShortCasimir.Double

/-! The trace of a compression computes the highest coefficient of the sandwich contraction. The latter is exactly half on the coroot line. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Z A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}
    {Y : T} {μ ν α β : T →ₗ[ℝ] ℝ} {x y : V}
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open RankOne Images
open scoped Submodule

namespace Context
variable (d : Context M Y μ α x)
include d

theorem compression_sandwich (e : Resolution M E) :
    tr (compression M x * (coroot α).val) = ⟪x,sandwich E (coroot α).val x⟫ := by
  let b := stdOrthonormalBasis ℝ V
  rw [tr_sum b,sandwich_apply,sum_apply,inner_sum]
  simp only [mul_apply_eq_comp,compression_apply,← e.expand,sum_apply,smul_apply,inner_sum,
    real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm,← b.sum_inner_mul_inner ((coroot α).val (E i x))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ContinuousLinearMap.adjoint_inner_right,d.torus.sym (coroot α).property,
    real_inner_comm]

theorem half_axis (e : Resolution M E) (q : μ (coroot α) = 4) (g : Reversal M J) :
    sandwich E (coroot α).val = (1/2:ℝ) • (coroot α).val := by
  have n : br (coroot α).val (sandwich E (coroot α).val) = 0 := by
    rw [e.natural d.closed d.polar d.derived_coroot,br_eq,sub_self,map_zero]
  obtain ⟨t,a⟩ := d.coroot_line (d.sandwich_mem e d.derived_coroot)
    (by rw [sandwich_adjoint,d.torus.sym (coroot α).property]) n
  have l := d.compression_trace q g
  rw [d.compression_sandwich e,a,smul_apply,mem_hSpace.mp d.top,q,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,d.unit] at l
  rw [a,show t = 1/2 by linarith]

end Context

end QINilpotent.PaperII.Spherical
