module

public import QINilpotent.PaperII.WittSystem.System

/-! An orthogonal hyperbolic plane contributes the root whose coordinate is the difference of the new and the former first coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {J : Type*} [DecidableEq J] {d : Pattern J}

structure Orthogonal (s : Signs ℂ I) (a b : I → ℂ) (P : Submodule ℂ (I → ℂ)) : Prop where
  plane : Plane s a b
  first : Perp s a P
  second : Perp s b P

namespace Orthogonal
variable (h : Orthogonal s a b P)
include h

omit [DecidableEq I] in
theorem across (m : u ∈ P) : Across s a b u := ⟨h.first _ m,h.second _ m⟩

theorem commute (k : Supported s P X) : ⁅s.wedge b a,X⁆ = 0 := by
  rw [← lie_skew,centralises k.skew (k.kill _ h.second) (k.kill _ h.first),neg_zero]

end Orthogonal

namespace System
variable (f : System d s u v P) (h : Orthogonal s a b P)
include h f

theorem new_xy : ⁅s.wedge b u,s.wedge v a⁆ = s.wedge v u - s.wedge b a :=
  h.plane.link (h.across f.left) (h.across f.right) f.plane.pair

theorem new_hx : ⁅s.wedge v u - s.wedge b a,s.wedge b u⁆ = (2:ℂ) • s.wedge b u := by
  rw [sub_lie,h.plane.lower (h.across f.left),s.lie_wedge (s.wedge_skew _ _),
    perp_wedge h.second f.right f.left,f.plane.top,zero_wedge,zero_add,sub_neg_eq_add,two_smul]

theorem new_hy : ⁅s.wedge v u - s.wedge b a,s.wedge v a⁆ = -((2:ℂ) • s.wedge v a) := by
  rw [sub_lie,h.plane.raise (h.across f.right),s.lie_wedge (s.wedge_skew _ _),
    perp_wedge h.first f.right f.left,f.plane.bottom,wedge_zero,add_zero,neg_wedge,two_smul]
  abel

theorem new_top : (s.wedge v u - s.wedge b a) *ᵥ a = -a := by
  rw [Matrix.sub_mulVec,perp_wedge h.first f.right f.left,h.plane.top,zero_sub]

theorem new_bottom : (s.wedge v u - s.wedge b a) *ᵥ b = b := by
  rw [Matrix.sub_mulVec,perp_wedge h.second f.right f.left,h.plane.bottom,zero_sub,neg_neg]

theorem new_regular : s.wedge v u - s.wedge b a ≠ 0 := by
  intro t
  have g := f.new_top h
  rw [t,Matrix.zero_mulVec] at g
  exact neg_ne_zero.mpr h.plane.ne g.symm

end System

end QINilpotent.PaperII.Witt
