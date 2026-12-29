module

public import QINilpotent.PaperII.OrthogonalUnits.Spaces

/-! Elementary matrices and their adjoints. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing

def E (K : Type*) [Field K] (i j : I) := Matrix.single i j (1:K)

theorem E_apply (i j k l : I) : E K i j k l = if i = k ∧ j = l then 1 else 0 :=
  Matrix.single_apply _ _ _ _ _

def diagDiff (K : Type*) [Field K] (i j : I) := E K i i - E K j j

section
variable [Fintype I]

theorem E_mul (i j k l : I) : E K i j * E K k l = if j = k then E K i l else 0 := by
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl,E,E,E,Matrix.single_mul_single_same,one_mul]
  rw [ite_eq_right h]
  exact Matrix.single_mul_single_of_ne _ _ _ _ h _

theorem E_mul_E (i j k l : I) (X : Matrix I I K) :
    E K i j * X * E K k l = X j k • E K i l := by
  rw [E,E,Matrix.single_mul_mul_single,one_mul,mul_one,E]
  ext a b
  simp [Matrix.single_apply]

theorem trace_E_mul (i j : I) (X : Matrix I I K) : (E K i j * X).trace = X j i := by
  rw [E,Matrix.trace_single_mul,one_smul]

end

namespace Signs
variable (s : Signs K I)

def rot (i j : I) := E K i j - s.σ i j • E K j i

def sym (i j : I) := E K i j + s.σ i j • E K j i

@[simp] theorem rot_self (i : I) : s.rot i i = 0 := by simp [rot]

@[simp] theorem sym_self (i : I) : s.sym i i = (2:K) • E K i i := by simp [sym,two_smul]

theorem reflect_E (i j : I) : s.reflect (E K i j) = s.σ i j • E K j i := by
  ext a b
  simp only [reflect_apply,E_apply,Matrix.smul_apply,smul_eq_mul]
  split
  · next h => obtain ⟨rfl,rfl⟩ := h; simp [s.σ_symm j i]
  · next h => rw [ite_eq_right (mt And.symm h),mul_zero,mul_zero]

theorem rot_mem (i j : I) : s.rot i j ∈ s.skews := by
  rw [mem_skews,rot,← reflect_E,map_sub,reflect_reflect,neg_sub]

theorem sym_mem [Fintype I] (h : i ≠ j) : s.sym i j ∈ s.traceless := by
  rw [mem_traceless,sym]
  constructor
  · rw [← reflect_E,map_add,reflect_reflect,add_comm]
  rw [Matrix.trace_add,Matrix.trace_smul,E,E,Matrix.trace_single_eq_of_ne _ _ _ h,
    Matrix.trace_single_eq_of_ne _ _ _ h.symm,smul_zero,add_zero]

theorem diag_mem [Fintype I] (i j : I) : diagDiff K i j ∈ s.traceless := by
  rw [mem_traceless,diagDiff,map_sub,reflect_E,reflect_E,σ_self,σ_self,one_smul,one_smul]
  exact ⟨rfl,by simp [E]⟩

end Signs

end QINilpotent.PaperII.OrthogonalModel
