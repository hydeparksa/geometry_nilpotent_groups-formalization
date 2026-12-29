module

public import QINilpotent.PaperII.VectorModel.Even

/-! The bracket of two off-diagonal blocks is an elementary exterior product. Their trace pairing is minus twice the underlying form. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b : I → K} {s : Signs K I}
variable [Fintype I]
namespace Signs
variable (s)

def wedge (a b : I → K) := s.tensor b a - s.tensor a b

omit [Fintype I] in
theorem wedge_skew (a b : I → K) : s.wedge a b ∈ s.skews := by
  rw [mem_skews,wedge,map_sub,reflect_tensor,reflect_tensor,neg_sub]

theorem block_product (a b : I → K) (i j : I) :
    (s.block a * s.block b) (some i) (some j) = -s.tensor a b i j := by
  simp [Matrix.mul_apply,Fintype.sum_option]

theorem block_scalar (a b : I → K) :
    (s.block a * s.block b) none none = - s.form a b := by
  simp [Matrix.mul_apply,Fintype.sum_option,form,dotProduct,flat]

theorem block_block [DecidableEq I] (a b : I → K) :
    ⁅s.block a,s.block b⁆ = pad (s.wedge a b) := by
  rw [Ring.lie_def]
  ext i j
  cases i <;> cases j
  · rw [Matrix.sub_apply,block_scalar,block_scalar,form_symm,sub_self,pad_none]
  · simp [Matrix.mul_apply,Fintype.sum_option]
  · simp [Matrix.mul_apply,Fintype.sum_option]
  rw [Matrix.sub_apply,block_product,block_product,neg_sub_neg,pad_apply,wedge,Matrix.sub_apply]

theorem block_pairing (a b : I → K) :
    pairing K _ (s.block a) (s.block b) = -2 * s.form a b := by
  change (s.block a * s.block b).trace = _
  rw [Matrix.trace,Fintype.sum_option]
  simp only [Matrix.diag_apply,block_scalar,block_product,Finset.sum_neg_distrib]
  change -s.form a b + -(s.tensor a b).trace = _
  rw [s.trace_tensor,s.form_symm b]
  ring

theorem wedge_apply (a b c : I → K) :
    s.wedge a b *ᵥ c = s.form a c • b - s.form b c • a := by
  rw [wedge,Matrix.sub_mulVec,tensor,tensor,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec]
  funext i
  simp [form,mul_comm]

end Signs

end QINilpotent.PaperII.OrthogonalModel
