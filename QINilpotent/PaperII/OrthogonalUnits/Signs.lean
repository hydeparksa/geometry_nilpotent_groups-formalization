module

public import QINilpotent.PaperII.ExtraPair.Criterion

/-! The diagonal orthogonal form for both models of Paper II §13. We allow either sign on each coordinate. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing

structure Signs (K I : Type*) [Field K] where
  ε : I → K
  sq : ∀ i, ε i * ε i = 1

namespace Signs
variable (s : Signs K I)

def σ (i j : I) := s.ε i * s.ε j

@[simp] theorem σ_self (i : I) : s.σ i i = 1 := s.sq i

theorem σ_symm (i j : I) : s.σ i j = s.σ j i := mul_comm _ _

@[simp] theorem σ_mul (i j k : I) : s.σ i j * s.σ j k = s.σ i k := by
  unfold σ
  rw [← mul_assoc,mul_assoc (s.ε i),s.sq,mul_one]

@[simp] theorem σ_sq (i j : I) : s.σ i j * s.σ i j = 1 := by
  unfold σ
  rw [mul_mul_mul_comm,s.sq,s.sq,one_mul]

theorem σ_ne (i j : I) : s.σ i j ≠ 0 := left_ne_zero_of_mul_eq_one (s.σ_sq i j)

def reflect : Matrix I I K →ₗ[K] Matrix I I K where
  toFun X := of fun i j => s.σ i j * X j i
  map_add' X Y := by ext; simp [mul_add]
  map_smul' c X := by ext; simp [mul_left_comm]

@[simp] theorem reflect_apply (X : Matrix I I K) (i j : I) :
    s.reflect X i j = s.σ i j * X j i := rfl

@[simp] theorem reflect_reflect (X : Matrix I I K) : s.reflect (s.reflect X) = X := by
  ext i j
  simp only [reflect_apply,← mul_assoc,σ_mul,σ_self,one_mul]

variable [Fintype I]

theorem reflect_mul (X Y : Matrix I I K) :
    s.reflect (X*Y) = s.reflect Y * s.reflect X := by
  ext i j
  simp only [reflect_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_mul_mul_comm,σ_mul,mul_comm (Y k i)]

@[simp] theorem reflect_trace (X : Matrix I I K) : (s.reflect X).trace = X.trace := by
  simp [Matrix.trace]

theorem reflect_lie [DecidableEq I] (X Y : Matrix I I K) :
    s.reflect ⁅X,Y⁆ = ⁅s.reflect Y,s.reflect X⁆ := by
  rw [Ring.lie_def,map_sub,s.reflect_mul,s.reflect_mul,Ring.lie_def]

end Signs

end QINilpotent.PaperII.OrthogonalModel
