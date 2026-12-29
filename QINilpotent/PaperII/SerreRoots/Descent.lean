module

public import QINilpotent.PaperII.SerreRoots.Geometry

/-! A positive norm gives a simple direction of descent, and reflection preserves the norm. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι V : Type*} [Field K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq ι] [Fintype ι] {o i j : ι} {d e : ι → ℤ} {A : Datum ι}
namespace Realisation
variable (R : Realisation V A o)

theorem weight_reflect (i : ι) (d : ι → ℤ) :
    R.weight (reflect A i d) = R.weight d - (mark A i d : ℝ) • R.beta i := by
  rw [reflect,weight_add,weight_zsmul,weight_unit,Int.cast_neg,neg_smul,sub_eq_add_neg]

@[simp] theorem sq_reflect (i : ι) (d : ι → ℤ) : R.sq (reflect A i d) = R.sq d := by
  have t := R.sq_unit i
  rw [sq,weight_unit] at t
  rw [sq,weight_reflect,sub_eq_add_neg,norm_add_sq_real,inner_neg_right,real_inner_smul_right,
    real_inner_comm,norm_neg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq]
  rw [reflect,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_add,Int.cast_mul]
  push_cast
  linear_combination ((mark A i d : ℝ) ^ 2) * t - (mark A i d : ℝ) * R.pair i d

theorem expand (d : ι → ℤ) :
    2 * R.sq d = ∑ i, (d i : ℝ) * (R.length i * (mark A i d : ℝ)) := by
  rw [sq,← real_inner_self_eq_norm_sq,pow_two,← mul_assoc]
  conv_lhs =>
    arg 2
    arg 1
    arg 2
    rw [weight]
  conv_lhs =>
    arg 2
    arg 2
    arg 1
    arg 2
    rw [← degree_sum d]
  rw [sum_inner,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,← R.pair i d]
  ring

theorem descent (p : 0 ≤ d) (h : 0 < R.sq d) : ∃ i, 0 < mark A i d := by
  by_contra! e
  have k : 2 * R.sq d ≤ 0 := by
    rw [R.expand]
    apply Finset.sum_nonpos
    intro i _
    have n : 0 ≤ d i := p i
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast n)
      (mul_nonpos_of_nonneg_of_nonpos (R.positive i).le (by exact_mod_cast e i))
  linarith

end Realisation

end QINilpotent.PaperII.Serre
