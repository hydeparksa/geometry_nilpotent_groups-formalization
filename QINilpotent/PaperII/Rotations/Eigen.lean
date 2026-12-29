module

public import QINilpotent.PaperII.Rotations.Operator

/-! The eigenvalue on the Clifford generators. By symmetry this
also controls the Clifford component of every image. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem System.sandwich (h : s.long.dot a a = 1) (b : Z) :
    s.J a * s.J b * s.J a = s.J b - (2 * s.long.dot a b) • s.J a := by
  have t := congrArg (fun T => T * s.J a) (s.anti a b)
  rw [add_mul,mul_assoc (s.J b),s.square h,mul_neg_one,smul_mul_assoc,one_mul,neg_smul] at t
  linear_combination (norm := module) t

theorem System.D_J (a : Z) :
    s.D (s.J a) = (3 - (finrank ℝ Z : ℝ) + (finrank ℝ U : ℝ) / 2) • s.J a := by
  have t := congrArg s.J (s.long.total a)
  simp only [map_sum,map_smul] at t
  simp only [s.D_apply,s.sandwich (s.long.unit _),s.coeff_J,map_smul,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    mul_smul,← Finset.smul_sum,t,← Nat.cast_smul_eq_nsmul ℝ]
  module

theorem System.coeff_D (A : Module.End ℝ U) :
    s.coeff (s.D A) = (3 - (finrank ℝ Z : ℝ) + (finrank ℝ U : ℝ) / 2) • s.coeff A := by
  rw [s.coeff_apply,s.coeff_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← s.self_adjoint,s.D_J,map_smul (pair),LinearMap.smul_apply,smul_eq_mul,mul_smul]

end QINilpotent.PaperII.Rotations
