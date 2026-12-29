module

public import QINilpotent.PaperII.LightChanges.Extend

/-! The adjoint relative to the signed form is a left inverse. This is all that will be needed for conjugation. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane s t i U)
variable {J : Type*} [Fintype J] (b₀ : OrthonormalBasis J ℝ U) (g : Module.End ℝ U)

omit [DecidableEq I] in
theorem adjoint_form (s : Signs ℝ I) (X : Matrix I I ℝ) (a b : I → ℝ) :
    s.form (s.reflect X *ᵥ a) b = s.form a (X *ᵥ b) := by
  have t := Matrix.trace_mul_comm (s.tensor b a) X
  rwa [s.tensor_mul_matrix,s.mul_tensor,s.trace_tensor,s.trace_tensor] at t

theorem regular (s : Signs ℝ I) (h : ∀ b, s.form a b = 0) : a = 0 := by
  funext j
  have q := h (Pi.single j 1)
  rw [Signs.form,dotProduct_single_one] at q
  exact (mul_eq_zero.mp q).resolve_left (left_ne_zero_of_mul_eq_one (s.sq j))

theorem inverse (h : ∀ u v, ⟪g u,g v⟫ = ⟪u,v⟫) :
    s.reflect (p.extend b₀ g) * p.extend b₀ g = 1 := by
  apply Matrix.mulVec_injective
  funext a
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  apply sub_eq_zero.mp
  apply regular s
  intro b
  rw [s.form_symm,s.form_sub,s.form_symm b _,adjoint_form,p.extend_form b₀ g h,
    s.form_symm,sub_self]

end Plane

end QINilpotent.PaperII.LightFrame
