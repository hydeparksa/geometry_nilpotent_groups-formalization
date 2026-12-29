module

public import QINilpotent.PaperII.MatrixRealForm.Descent

/-! The two isotropic vectors of a hyperbolic plane and the elementary diagonal operator which reads their weights. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

structure Plane (s : Signs ℂ I) (a b : I → ℂ) : Prop where
  left : s.form a a = 0
  right : s.form b b = 0
  pair : s.form a b = 1

structure Across (s : Signs ℂ I) (a b u : I → ℂ) : Prop where
  left : s.form a u = 0
  right : s.form b u = 0

def Perp (s : Signs ℂ I) (x : I → ℂ) (P : Submodule ℂ (I → ℂ)) :=
  ∀ y ∈ P, s.form x y = 0

omit [DecidableEq I] in
theorem Across.swap (h : Across s a b u) : Across s b a u := ⟨h.right,h.left⟩

omit [DecidableEq I] in
theorem Across.exchange (p : Across s a b u) (q : Across s a b v) :
    Across s u v a ∧ Across s u v b := by
  constructor <;> constructor
  · rw [s.form_symm,p.left]
  · rw [s.form_symm,q.left]
  · rw [s.form_symm,p.right]
  rw [s.form_symm,q.right]

omit [DecidableEq I] in
theorem Across.diagonal (p : Across s a b u) : s.wedge b a *ᵥ u = 0 := by
  rw [s.wedge_apply,p.left,p.right,zero_smul,zero_smul,sub_zero]

namespace Plane
variable (h : Plane s a b)
include h
omit [DecidableEq I]

theorem flip : Plane s b a := ⟨h.right,h.left,(s.form_symm b a).trans h.pair⟩

theorem ne : a ≠ 0 := by
  intro t
  have g := h.pair
  rw [t,s.form_symm,Signs.form,dotProduct_zero] at g
  exact zero_ne_one g

theorem top : s.wedge b a *ᵥ a = a := by
  rw [s.wedge_apply,h.flip.pair,h.left,one_smul,zero_smul,sub_zero]

theorem bottom : s.wedge b a *ᵥ b = -b := by
  rw [s.wedge_apply,h.right,h.pair,zero_smul,one_smul,zero_sub]

theorem sum_square : s.form (a+b) (a+b) = 2 := by
  rw [s.form_add,s.form_symm (a+b),s.form_add,s.form_symm (a+b),s.form_add,
    h.left,h.pair,h.flip.pair,h.right]
  norm_num

end Plane

end QINilpotent.PaperII.Witt
