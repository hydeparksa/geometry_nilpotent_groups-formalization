module

public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Basic.Real.Basic

/-! The semisimple part of a commuting expression can be computed term by term, entirely over the reals. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Jordan
open Module Set
open Algebra Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B S T : Module.End ℝ E}

structure Part (A S : Module.End ℝ E) : Prop where
  comm : Commute A S
  semisimple : S.IsSemisimple
  nil : IsNilpotent (A - S)

namespace Part

theorem unipotent (nil : IsNilpotent (A - 1)) : Part A 1 :=
  ⟨Commute.one_right _,Module.End.isSemisimple_id,nil⟩

theorem zero_on (h : Part A S) (x : E) (hx : A x = 0) : S x = 0 := by
  have he : x ∈ A.genEigenspace 0 1 := by rw [Module.End.genEigenspace_one,zero_smul,sub_zero]; exact hx
  simpa only [zero_smul] using Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil
    he h.comm h.semisimple.isFinitelySemisimple h.nil

variable [FiniteDimensional ℝ E]

theorem exists_part (A : Module.End ℝ E) : ∃ S, Part A S := by
  obtain ⟨N,_,S,hS,nil,ss,e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := A)
  exact ⟨S,Algebra.commute_of_mem_adjoin_singleton_of_commute hS (.refl _),ss,
    by rwa [e,add_sub_cancel_right]⟩

theorem sub (a : Part A S) (b : Part B T) (ab : Commute A B) (at' : Commute A T)
    (sb : Commute S B) (st : Commute S T) : Part (A-B) (S-T) := by
  refine ⟨(a.comm.sub_right at').sub_left (sb.symm.sub_right b.comm),
    a.semisimple.sub_of_commute st b.semisimple,?_⟩
  rw [show A-B-(S-T) = A-S-(B-T) by abel]
  exact ((ab.sub_right at').sub_left (sb.sub_right st)).isNilpotent_sub a.nil b.nil

theorem mul (a : Part A S) (b : Part B T) (ab : Commute A B) (at' : Commute A T)
    (sb : Commute S B) (st : Commute S T) : Part (A*B) (S*T) := by
  refine ⟨(a.comm.mul_right at').mul_left (sb.symm.mul_right b.comm),
    a.semisimple.mul_of_commute st b.semisimple,?_⟩
  rw [show A*B-S*T = (A-S)*B + S*(B-T) by rw [sub_mul,mul_sub]; abel]
  have h₀ := ab.sub_left sb
  have h₁ := sb.sub_right st
  have h₂ : Commute ((A-S)*B) (S*(B-T)) :=
    (((a.comm.sub_left (.refl _)).mul_left sb.symm)).mul_right
      (((h₀.sub_right (at'.sub_left st)).mul_left ((Commute.refl B).sub_right b.comm)))
  exact h₂.isNilpotent_add (h₀.isNilpotent_mul_right a.nil) (h₁.isNilpotent_mul_left b.nil)

end Part

end QINilpotent.PaperI.Moving.Jordan
