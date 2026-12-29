module

public import QINilpotent.PaperII.SymmetricModel.Simple

/-! Rank-one operators with the second vector lowered by the orthogonal form. -/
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

def flat (a : I → K) := fun i => s.ε i * a i

def tensor (a b : I → K) := vecMulVec a (s.flat b)

@[simp] theorem tensor_apply (a b : I → K) (i j : I) :
    s.tensor a b i j = a i * (s.ε j * b j) := rfl

theorem tensor_smul (t : K) (a b : I → K) :
    s.tensor a (t • b) = t • s.tensor a b := by
  ext i j
  simp only [tensor_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem smul_tensor (t : K) (a b : I → K) :
    s.tensor (t • a) b = t • s.tensor a b := by
  ext i j
  simp only [tensor_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]

@[simp] theorem tensor_zero (a : I → K) : s.tensor a 0 = 0 := by ext; simp

@[simp] theorem zero_tensor (b : I → K) : s.tensor 0 b = 0 := by ext; simp

theorem tensor_ne (n : a ≠ 0) : s.tensor a a ≠ 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp n
  exact fun q => mul_ne_zero h (mul_ne_zero (left_ne_zero_of_mul_eq_one (s.sq i)) h)
    (congrArg (fun M => M i i) q)

@[simp] theorem reflect_tensor (a b : I → K) : s.reflect (s.tensor a b) = s.tensor b a := by
  ext i j
  rw [reflect_apply,tensor_apply,tensor_apply,σ]
  calc
    _ = s.ε i * s.ε i * (b i * (s.ε j * a j)) := by ring
    _ = _ := by rw [s.sq,one_mul]

variable [Fintype I]

def form (a b : I → K) := s.flat a ⬝ᵥ b

theorem form_symm (a b : I → K) : s.form a b = s.form b a := by
  unfold form flat dotProduct
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem form_smul (a b : I → K) (t : K) : s.form a (t • b) = t * s.form a b :=
  dotProduct_smul _ _ _

theorem tensor_mul (a b c d : I → K) :
    s.tensor a b * s.tensor c d = s.form b c • s.tensor a d := by
  rw [tensor,tensor,Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp only [vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,tensor,form]
  ring

theorem trace_tensor (a b : I → K) : (s.tensor a b).trace = s.form b a := by
  rw [tensor,Matrix.trace_vecMulVec,dotProduct_comm]
  rfl

theorem mul_tensor (X : Matrix I I K) (a b : I → K) :
    X * s.tensor a b = s.tensor (X *ᵥ a) b := Matrix.mul_vecMulVec _ _ _

theorem tensor_mul_matrix (X : Matrix I I K) (a b : I → K) :
    s.tensor a b * X = s.tensor a (s.reflect X *ᵥ b) := by
  rw [← s.reflect_reflect (s.tensor a b * X),s.reflect_mul,s.reflect_tensor,s.mul_tensor,
    s.reflect_tensor]

end Signs

end QINilpotent.PaperII.OrthogonalModel
