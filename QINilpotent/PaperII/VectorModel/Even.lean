module

public import QINilpotent.PaperII.VectorModel.Blocks

/-! The even part is a copy of the skew matrices. Its adjoint action on the off-diagonal blocks is the natural action on their columns. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b : I → K} {s : Signs K I}
variable [Fintype I]

theorem pad_mul (X Y : Matrix I I K) : pad (X * Y) = pad X * pad Y := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_option]

def embed [DecidableEq I] : Matrix I I K →ₗ⁅K⁆ Ambient K I where
  __ := pad
  map_lie' {X Y} := by
    change pad ⁅X,Y⁆ = ⁅pad X,pad Y⁆
    rw [Ring.lie_def,map_sub,pad_mul,pad_mul,Ring.lie_def]

@[simp] theorem embed_apply [DecidableEq I] (X : Matrix I I K) : embed X = pad X := rfl

namespace Signs
variable (s)

theorem skew_sum (h : X ∈ s.skews) (a : I → K) (j : I) :
    ∑ i, s.ε i * a i * X i j = -(s.ε j * (X *ᵥ a) j) := by
  rw [Matrix.mulVec_apply,dotProduct,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.skew_entry h j i,σ]
  change _ = -(s.ε j * (X j i * a i))
  calc
    _ = -(s.ε i * s.ε i * (s.ε j * (X j i * a i))) := by ring
    _ = _ := by rw [s.sq,one_mul]

theorem pad_block [DecidableEq I] (h : X ∈ s.skews) (a : I → K) :
    ⁅pad X,s.block a⁆ = s.block (X *ᵥ a) := by
  rw [Ring.lie_def]
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_option,
    Finset.sum_neg_distrib,s.skew_sum h]
  rfl

theorem pad_pairing (X : Matrix I I K) (a : I → K) : pairing K _ (pad X) (s.block a) = 0 := by
  change (pad X * s.block a).trace = 0
  simp [Matrix.trace,Fintype.sum_option,Matrix.mul_apply]

end Signs

theorem pairing_pad (X Y : Matrix I I K) : pairing K _ (pad X) (pad Y) = pairing K _ X Y := by
  change (pad X * pad Y).trace = (X*Y).trace
  rw [← pad_mul]
  simp [Matrix.trace,Fintype.sum_option]

end QINilpotent.PaperII.OrthogonalModel
