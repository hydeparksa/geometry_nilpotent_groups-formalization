module

public import QINilpotent.PaperII.SymmetricModel.Cubic

/-! A polynomial in the infinitesimal rotation isolates the trace-free part of its two by two corner. The calculation works for either signature. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I]

theorem fourth (R X : Matrix I I K) : ⁅R,⁅R,⁅R,⁅R,X⁆⁆⁆⁆ =
    (R*R*R)*R*X + X*((R*R*R)*R) -
    (4:K) • ((R*R*R)*X*R + R*X*(R*R*R)) + (6:K) • ((R*R)*X*(R*R)) := by
  simp only [Ring.lie_def,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc]
  module

theorem second (R X : Matrix I I K) : ⁅R,⁅R,X⁆⁆ =
    R*R*X + X*(R*R) - (2:K) • (R*X*R) := by
  simp only [Ring.lie_def,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc]
  module

namespace Signs
variable (s : Signs K I)

theorem polynomial (h : i ≠ j) (X : Matrix I I K) :
    let R := s.rot i j
    ⁅R,⁅R,⁅R,⁅R,X⁆⁆⁆⁆ + s.σ i j • ⁅R,⁅R,X⁆⁆ =
      (6:K) • (s.σ i j • (R*X*R) + corner K i j * X * corner K i j) := by
  dsimp only
  rw [fourth,second,s.rot_cube h]
  have q : (s.rot i j*s.rot i j)*X*(s.rot i j*s.rot i j) =
      corner K i j * X * corner K i j := by
    rw [s.rot_square h,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,neg_mul_neg,σ_sq,one_smul]
  rw [q]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  module

end Signs

end QINilpotent.PaperII.OrthogonalModel
