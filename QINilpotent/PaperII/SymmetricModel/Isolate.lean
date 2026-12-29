module

public import QINilpotent.PaperII.SymmetricModel.Fourth

/-! Apply the corner projection to a vector in a stable subspace. This retains exactly a diagonal difference and one symmetric off-diagonal entry. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s : Signs K I)
variable [Fintype I]

omit [DecidableEq I] [Fintype I] in
theorem sign_action (i j : I) (X : Matrix I I K) : s.σ i j • (s.σ i j • X) = X := by
  rw [smul_smul,σ_sq,one_smul]

theorem corner_calc (m : X ∈ s.traceless) (i j : I) :
    s.σ i j • (s.rot i j * X * s.rot i j) + corner K i j * X * corner K i j =
      (X i i - X j j) • diagDiff K i j + (2*X i j) • s.sym i j := by
  simp only [rot,corner,diagDiff,sym,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,E_mul_E,s.self_entry m i j,
    mul_smul,smul_sub,s.sign_action]
  module

def Stable (N : Submodule K (Matrix I I K)) : Prop :=
  ∀ R ∈ s.skews, ∀ X ∈ N, ⁅R,X⁆ ∈ N

variable [CharZero K] {N : Submodule K (Matrix I I K)}

theorem isolate (t : s.Stable N) (m : X ∈ s.traceless) (b : X ∈ N) (a : i ≠ j) :
    (X i i - X j j) • diagDiff K i j + (2*X i j) • s.sym i j ∈ N := by
  have f := t _ (s.rot_mem i j)
  have h := f _ (f _ b)
  have g := N.add_mem (f _ (f _ h)) (N.smul_mem (s.σ i j) h)
  rwa [s.polynomial a,s.corner_calc m,N.smul_mem_iff (by norm_num : (6:K) ≠ 0)] at g

end Signs

end QINilpotent.PaperII.OrthogonalModel
