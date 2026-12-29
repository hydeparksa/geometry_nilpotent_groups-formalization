module

public import QINilpotent.PaperII.SymmetricModel.Tensor

/-! The square of a null vector has square zero as a matrix. Moreover its double bracket with every infinitesimal rotation vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s : Signs K I)
variable {a b c d : I → K}
variable [Fintype I]

theorem skew_mul (m : X ∈ s.skews) (a b : I → K) :
    s.tensor a b * X = - s.tensor a (X *ᵥ b) := by
  rw [tensor_mul_matrix,s.mem_skews.mp m,Matrix.neg_mulVec,← neg_one_smul K (X *ᵥ b),
    tensor_smul,neg_one_smul]

theorem skew_orthogonal [CharZero K] (m : X ∈ s.skews) (a : I → K) :
    s.form a (X *ᵥ a) = 0 := by
  have t := Matrix.trace_mul_comm X (s.tensor a a)
  rw [s.skew_mul m,s.mul_tensor,Matrix.trace_neg,s.trace_tensor,s.trace_tensor,
    s.form_symm (X *ᵥ a),eq_neg_iff_add_eq_zero,← two_mul] at t
  exact (mul_eq_zero.mp t).resolve_left two_ne_zero

theorem null_of_weight [CharZero K] (m : X ∈ s.skews) {t : K} (h : X *ᵥ a = t • a)
    (n : t ≠ 0) : s.form a a = 0 := by
  have q := s.skew_orthogonal m a
  rw [h,form_smul] at q
  exact (mul_eq_zero.mp q).resolve_left n

variable [DecidableEq I]

theorem tensor_lie (m : X ∈ s.skews) (a b : I → K) :
    ⁅X,s.tensor a b⁆ = s.tensor (X *ᵥ a) b + s.tensor a (X *ᵥ b) := by
  rw [Ring.lie_def,mul_tensor,s.skew_mul m,sub_neg_eq_add]

theorem tensor_weight (m : X ∈ s.skews) {t : K} (h : X *ᵥ a = t • a) :
    ⁅X,s.tensor a a⁆ = (2*t) • s.tensor a a := by
  rw [s.tensor_lie m,h,tensor_smul,smul_tensor,mul_smul,two_smul]

theorem tensor_double [CharZero K] (m : X ∈ s.skews) (h : s.form a a = 0) :
    ⁅s.tensor a a,⁅s.tensor a a,X⁆⁆ = 0 := by
  rw [second,tensor_mul,h,zero_smul,Matrix.zero_mul,Matrix.mul_zero,s.skew_mul m,
    Matrix.neg_mul,tensor_mul,s.form_symm (X *ᵥ a),s.skew_orthogonal m,zero_smul,neg_zero,smul_zero,
    add_zero,sub_zero]

end Signs

end QINilpotent.PaperII.OrthogonalModel
