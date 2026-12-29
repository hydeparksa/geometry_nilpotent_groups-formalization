module

public import QINilpotent.PaperII.WittBase.Three

/-! In dimension four the two simple roots are orthogonal. They correspond to the two possible orders of the old hyperbolic pair. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

structure Fork (s : Signs ℂ I) (a b u v : I → ℂ) : Prop where
  plane : Plane s a b
  old : Plane s u v
  fst : Across s a b u
  snd : Across s a b v

namespace Fork
variable (h : Fork s a b u v)
include h

omit [DecidableEq I] in
theorem flip : Fork s a b v u := ⟨h.plane,h.old.flip,h.snd,h.fst⟩

omit [DecidableEq I] in
theorem ab : Across s u v a := (h.fst.exchange h.snd).1

omit [DecidableEq I] in
theorem bb : Across s u v b := (h.fst.exchange h.snd).2

theorem commute : ⁅s.wedge v u - s.wedge b a,s.wedge u v - s.wedge b a⁆ = 0 := by
  have t := centralises (s.wedge_skew v u) h.bb.diagonal h.ab.diagonal
  rw [s.wedge_swap v u,sub_lie,lie_sub,lie_sub,lie_neg,lie_neg,lie_self,t,lie_self,
    ← lie_skew (s.wedge b a),t]
  simp

theorem hx : ⁅s.wedge v u - s.wedge b a,s.wedge b u⁆ = (2:ℂ) • s.wedge b u := by
  rw [sub_lie,h.plane.lower h.fst,s.lie_wedge (s.wedge_skew _ _),h.bb.diagonal,h.old.top,
    zero_wedge,zero_add,sub_neg_eq_add,two_smul]

theorem hy : ⁅s.wedge v u - s.wedge b a,s.wedge v a⁆ = -((2:ℂ) • s.wedge v a) := by
  rw [sub_lie,h.plane.raise h.snd,s.lie_wedge (s.wedge_skew _ _),h.ab.diagonal,h.old.bottom,
    wedge_zero,add_zero,neg_wedge,two_smul]
  abel

theorem hx_other : ⁅s.wedge v u - s.wedge b a,s.wedge b v⁆ = 0 := by
  rw [sub_lie,h.plane.lower h.snd,s.lie_wedge (s.wedge_skew _ _),h.bb.diagonal,h.old.bottom,
    zero_wedge,zero_add,wedge_neg,sub_self]

theorem hy_other : ⁅s.wedge v u - s.wedge b a,s.wedge u a⁆ = 0 := by
  rw [sub_lie,h.plane.raise h.fst,s.lie_wedge (s.wedge_skew _ _),h.ab.diagonal,h.old.top,
    wedge_zero,add_zero,sub_self]

theorem xy_other : ⁅s.wedge b u,s.wedge u a⁆ = 0 := by
  rw [s.lie_wedge (s.wedge_skew _ _),h.plane.down h.fst,h.old.killed' h.bb,
    s.wedge_self,zero_wedge,add_zero]

theorem xy : ⁅s.wedge b u,s.wedge v a⁆ = s.wedge v u - s.wedge b a :=
  h.plane.link h.fst h.snd h.old.pair

end Fork

end QINilpotent.PaperII.Witt
