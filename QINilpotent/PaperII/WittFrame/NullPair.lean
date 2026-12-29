module

public import QINilpotent.PaperII.WittFrame.Axes

/-! Construct a hyperbolic plane on two axes, with imaginary coefficient for two spatial axes and real coefficient for the first time-space pair. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {i j k t : I} {S T : Finset I}

noncomputable def plus (i j : I) (c : ℂ) := axis i + c • axis j

noncomputable def minus (s : Signs ℂ I) (i j : I) (c : ℂ) :=
  (s.ε i / 2) • (axis i - c • axis j)

structure Two (s : Signs ℂ I) (i j : I) (c : ℂ) : Prop where
  ne : i ≠ j
  balance : c*c*s.ε j = -s.ε i

namespace Two
variable {c : ℂ} (h : Two s i j c)
include h
omit [DecidableEq I] [Fintype I]

theorem coeff : c ≠ 0 := by
  intro b
  have t := h.balance
  rw [b,zero_mul,zero_mul] at t
  exact neg_ne_zero.mpr (left_ne_zero_of_mul_eq_one (s.sq i)) t.symm

end Two

namespace Two
variable {c : ℂ} (h : Two s i j c)
include h

theorem plane : Plane s (plus i j c) (minus s i j c) := by
  have a : ∀ u v : ℂ, s.form (plus i j u) (plus i j v) = s.ε i + u*v*s.ε j := by
    intro u v
    unfold plus
    rw [s.form_add,s.form_smul,s.form_symm (axis i + _),s.form_symm (axis i + _),
      s.form_add,s.form_add,s.form_smul,s.form_smul,axis_square,axis_square,
      axis_orthogonal _ h.ne,axis_orthogonal _ h.ne.symm]
    ring
  have b : minus s i j c = (s.ε i / 2) • plus i j (-c) := by
    rw [plus,neg_smul,← sub_eq_add_neg,minus]
  rw [b]
  constructor
  · rw [a,h.balance,add_neg_cancel]
  · rw [s.form_smul,s.form_symm,s.form_smul,a,neg_mul_neg,h.balance,
      add_neg_cancel,mul_zero,mul_zero]
  rw [s.form_smul,a,mul_neg,neg_mul,h.balance,neg_neg]
  linear_combination s.sq i

end Two

theorem null_pair_orthogonal (s : Signs ℂ I) (c : ℂ) (p : i ≠ k) (q : j ≠ k) :
    Across s (plus i j c) (minus s i j c) (axis k) := by
  constructor
  · rw [s.form_symm,plus,s.form_add,s.form_smul,axis_orthogonal _ p.symm,
      axis_orthogonal _ q.symm,mul_zero,add_zero]
  rw [s.form_symm,minus,s.form_smul,s.form_sub,s.form_smul,axis_orthogonal _ p.symm,
    axis_orthogonal _ q.symm,mul_zero,sub_zero,mul_zero]

end QINilpotent.PaperII.Witt
