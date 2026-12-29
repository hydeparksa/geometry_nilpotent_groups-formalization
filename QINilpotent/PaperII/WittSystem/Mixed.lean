module

public import QINilpotent.PaperII.WittSystem.NewRoot

/-! Mixed commutators with the old simple pairs. The ordinary highest vector is killed by the old raisings and its opposite by the old lowerings. -/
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
namespace System
variable (f : System d s u v P) (h : Orthogonal s a b P)

include h f

theorem commute (i : J) : ⁅f.r.H i,s.wedge v u - s.wedge b a⁆ = 0 := by
  rw [lie_sub,centralises (f.H i).skew ((f.H i).kill _ h.second) ((f.H i).kill _ h.first),
    sub_zero,s.lie_wedge (f.H i).skew,f.ht,f.hb,s.smul_wedge,s.wedge_smul,neg_smul,
    add_neg_cancel]

theorem column_x (i : J) : ⁅f.r.H i,s.wedge b u⁆ = -(d.mark i : ℂ) • s.wedge b u := by
  rw [s.lie_wedge (f.H i).skew,(f.H i).kill _ h.second,zero_wedge,zero_add,f.ht,s.wedge_smul]

theorem column_y (i : J) : ⁅f.r.H i,s.wedge v a⁆ = (d.mark i : ℂ) • s.wedge v a := by
  rw [s.lie_wedge (f.H i).skew,(f.H i).kill _ h.first,wedge_zero,add_zero,f.hb,s.smul_wedge]

theorem row_x (i : J) : ⁅s.wedge v u - s.wedge b a,f.r.X i⁆ =
    -(d.first i : ℂ) • f.r.X i := by
  rw [sub_lie,h.commute (f.X i),sub_zero,f.tx]

theorem row_y (i : J) : ⁅s.wedge v u - s.wedge b a,f.r.Y i⁆ =
    (d.first i : ℂ) • f.r.Y i := by
  rw [sub_lie,h.commute (f.Y i),sub_zero,f.ty]

theorem opposite_x (i : J) : ⁅f.r.X i,s.wedge v a⁆ = 0 :=
  centralises (f.X i).skew (f.bot i) ((f.X i).kill _ h.first)

theorem opposite_y (i : J) : ⁅s.wedge b u,f.r.Y i⁆ = 0 := by
  rw [← lie_skew,centralises (f.Y i).skew ((f.Y i).kill _ h.second) (f.top i),neg_zero]

end System

end QINilpotent.PaperII.Witt
