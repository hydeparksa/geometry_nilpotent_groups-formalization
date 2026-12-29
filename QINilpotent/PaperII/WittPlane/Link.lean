module

public import QINilpotent.PaperII.WittPlane.Plane

/-! Linking a new hyperbolic plane to an old pair of dual vectors. The same commutator calculation includes the short final root in odd dimension. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

omit [DecidableEq I] [Fintype I] in
theorem zero_wedge (s : Signs ℂ I) (x : I → ℂ) : s.wedge 0 x = 0 := by
  rw [Signs.wedge,s.tensor_zero,s.zero_tensor,sub_zero]

omit [DecidableEq I] [Fintype I] in
theorem wedge_zero (s : Signs ℂ I) (x : I → ℂ) : s.wedge x 0 = 0 := by
  rw [Signs.wedge,s.tensor_zero,s.zero_tensor,sub_zero]

omit [DecidableEq I] [Fintype I] in
theorem neg_wedge (s : Signs ℂ I) (x y : I → ℂ) : s.wedge (-x) y = -s.wedge x y := by
  rw [← neg_one_smul ℂ x,s.smul_wedge,neg_one_smul]

omit [DecidableEq I] [Fintype I] in
theorem wedge_neg (s : Signs ℂ I) (x y : I → ℂ) : s.wedge x (-y) = -s.wedge x y := by
  rw [← neg_one_smul ℂ y,s.wedge_smul,neg_one_smul]

theorem centralises (m : X ∈ s.skews) (p : X *ᵥ a = 0) (q : X *ᵥ b = 0) :
    ⁅X,s.wedge a b⁆ = 0 := by
  rw [s.lie_wedge m,p,q,zero_wedge,wedge_zero,zero_add]

namespace Plane
variable (h : Plane s a b)
include h

omit [DecidableEq I] in
theorem down (p : Across s a b u) : s.wedge b u *ᵥ a = u := by
  rw [s.wedge_apply,h.flip.pair,s.form_symm u a,p.left,one_smul,zero_smul,sub_zero]

omit [DecidableEq I] in
theorem killed (p : Across s a b u) : s.wedge b u *ᵥ b = 0 := by
  rw [s.wedge_apply,h.right,s.form_symm u b,p.right,zero_smul,zero_smul,sub_zero]

omit [DecidableEq I] in
theorem killed' (p : Across s a b u) : s.wedge u a *ᵥ a = 0 := by
  rw [s.wedge_apply,h.left,s.form_symm u a,p.left,zero_smul,zero_smul,sub_zero]

theorem link (p : Across s a b u) (q : Across s a b v) (g : s.form u v = 1) :
    ⁅s.wedge b u,s.wedge v a⁆ = s.wedge v u - s.wedge b a := by
  have t : s.wedge b u *ᵥ v = -b := by
    rw [s.wedge_apply,q.right,g,zero_smul,one_smul,zero_sub]
  rw [s.lie_wedge (s.wedge_skew _ _),h.down p,t,neg_wedge,add_comm,sub_eq_add_neg]

theorem lower (p : Across s a b u) :
    ⁅s.wedge b a,s.wedge b u⁆ = -s.wedge b u := by
  rw [s.lie_wedge (s.wedge_skew _ _),h.bottom,p.diagonal,neg_wedge,wedge_zero,add_zero]

theorem raise (p : Across s a b u) : ⁅s.wedge b a,s.wedge u a⁆ = s.wedge u a := by
  rw [s.lie_wedge (s.wedge_skew _ _),h.top,p.diagonal,zero_wedge,zero_add]

end Plane

end QINilpotent.PaperII.Witt
