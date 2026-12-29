module

public import QINilpotent.PaperII.OrthogonalUnits.Brackets

/-! The elementary rotation on a coordinate plane satisfies a cubic identity. Its square is a scalar times the projection onto that plane. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing

def corner (K : Type*) [Field K] (i j : I) := E K i i + E K j j

namespace Signs
variable (s : Signs K I) [Fintype I]

theorem rot_square (h : i ≠ j) :
    s.rot i j * s.rot i j = -(s.σ i j) • corner K i j := by
  simp only [rot,corner,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,E_mul,
    ite_eq_right h,ite_eq_right h.symm,ite_true,smul_zero]
  module

theorem corner_rot (h : i ≠ j) : corner K i j * s.rot i j = s.rot i j := by
  simp [corner,rot,Matrix.add_mul,Matrix.mul_sub,E_mul,h,h.symm]

theorem rot_cube (h : i ≠ j) :
    s.rot i j * s.rot i j * s.rot i j = -(s.σ i j) • s.rot i j := by
  rw [s.rot_square h,Matrix.smul_mul,s.corner_rot h]

end Signs

end QINilpotent.PaperII.OrthogonalModel
