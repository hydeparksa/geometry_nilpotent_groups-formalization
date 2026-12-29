module

public import QINilpotent.PaperII.OrthogonalUnits.Regular
public import Mathlib.Tactic.Module

/-! Elementary bracket formulas. Two traceless self-adjoint matrices give every elementary rotation. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s : Signs K I)

theorem rot_rev (i j : I) : s.rot j i = -(s.σ i j) • s.rot i j := by
  rw [rot,rot,s.σ_symm j i,neg_smul,smul_sub,smul_smul,σ_sq,one_smul,neg_sub]

theorem sym_rev (i j : I) : s.sym j i = s.σ i j • s.sym i j := by
  rw [sym,sym,s.σ_symm j i,smul_add,smul_smul,σ_sq,one_smul,add_comm]

variable [Fintype I]

theorem rot_rot (a : i ≠ j) (b : j ≠ k) (c : i ≠ k) :
    ⁅s.rot i j,s.rot j k⁆ = s.rot i k := by
  simp [Ring.lie_def,rot,Matrix.sub_mul,Matrix.mul_sub,E_mul,
    a,a.symm,b,b.symm,c,c.symm,smul_smul]

theorem rot_sym (a : i ≠ j) :
    ⁅s.rot i j,s.sym i j⁆ = (2 * s.σ i j) • diagDiff K i j := by
  simp only [Ring.lie_def,rot,sym,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,E_mul,ite_eq_right a,ite_eq_right a.symm,
    ite_true,smul_zero,diagDiff]
  module

theorem rot_diff (a : i ≠ j) :
    ⁅s.rot i j,diagDiff K i j⁆ = (-2:K) • s.sym i j := by
  simp only [Ring.lie_def,rot,sym,diagDiff,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,E_mul,ite_eq_right a,ite_eq_right a.symm,
    ite_true,smul_zero]
  module

theorem rot_diff_other (a : i ≠ j) (b : j ≠ k) (c : i ≠ k) :
    ⁅s.rot i j,diagDiff K i k⁆ = -s.sym i j := by
  simp [Ring.lie_def,rot,diagDiff,sym,Matrix.sub_mul,Matrix.mul_sub,
    E_mul,a,a.symm,b,b.symm,c,c.symm]
  module

theorem diff_sym (a : i ≠ j) :
    ⁅diagDiff K i j,s.sym i j⁆ = (2:K) • s.rot i j := by
  simp only [Ring.lie_def,rot,sym,diagDiff,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,E_mul,ite_eq_right a,ite_eq_right a.symm,
    ite_true,smul_zero]
  module

theorem brackets [CharZero K] (N : Submodule K (Matrix I I K))
    (h : ∀ X ∈ s.traceless, ∀ Y ∈ s.traceless, ⁅X,Y⁆ ∈ N) : s.skews ≤ N := by
  apply s.rot_span
  intro i j
  by_cases a : i = j
  · rw [a,rot_self]; exact N.zero_mem
  have t := h _ (s.diag_mem i j) _ (s.sym_mem a)
  rwa [s.diff_sym a,N.smul_mem_iff two_ne_zero] at t

end Signs

end QINilpotent.PaperII.OrthogonalModel
