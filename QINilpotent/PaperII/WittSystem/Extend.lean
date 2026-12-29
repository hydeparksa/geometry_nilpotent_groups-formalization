module

public import QINilpotent.PaperII.WittSystem.Mixed

/-! Assemble the simple system after adjoining a hyperbolic plane. All the previous generators occur unchanged. -/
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

noncomputable def longer (h : Orthogonal s a b P) : Chevalley ℂ d.larger.A (Matrix I I ℂ) where
  X := fun i => Option.elim i (s.wedge b u) f.r.X
  Y := fun i => Option.elim i (s.wedge v a) f.r.Y
  H := fun i => Option.elim i (s.wedge v u - s.wedge b a) f.r.H
  hh := by
    rintro (_|i) (_|j)
    · exact lie_self _
    · change ⁅s.wedge v u - s.wedge b a,f.r.H j⁆ = 0
      rw [← lie_skew,f.commute h,neg_zero]
    · exact f.commute h i
    exact f.r.hh i j
  hx := by
    rintro (_|i) (_|j)
    · rw [Datum.entry,ite_eq_left rfl,Int.cast_ofNat]
      exact f.new_hx h
    · rw [d.larger_row,Int.cast_neg,Int.cast_natCast]
      exact f.row_x h j
    · rw [d.larger_column,Int.cast_neg,Int.cast_natCast]
      exact f.column_x h i
    rw [d.larger_old]
    exact f.r.hx i j
  hy := by
    rintro (_|i) (_|j)
    · rw [Datum.entry,ite_eq_left rfl,Int.cast_ofNat]
      exact f.new_hy h
    · rw [d.larger_row,Int.cast_neg,Int.cast_natCast,neg_smul,neg_neg]
      exact f.row_y h j
    · rw [d.larger_column,Int.cast_neg,Int.cast_natCast,neg_smul,neg_neg]
      exact f.column_y h i
    rw [d.larger_old]
    exact f.r.hy i j
  xy := by
    rintro (_|i) (_|j)
    · exact f.new_xy h
    · exact f.opposite_y h j
    · exact f.opposite_x h i
    simp only [Option.elim_some,Option.some.injEq,f.r.xy]

theorem old_included (h : Orthogonal s a b P) : f.r.generated ≤ (f.longer h).generated := by
  apply LieSubalgebra.lieSpan_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact (f.longer h).X_mem (some i)
  exact (f.longer h).Y_mem (some i)

theorem longer_full (h : Orthogonal s a b P) :
    Full s (f.longer h).generated (enlarge a b P) := by
  have g : Full s (f.longer h).generated P := fun x m y n => f.old_included h (f.full _ m _ n)
  obtain ⟨w,z,n,r⟩ := f.middle
  exact g.step h.first h.second h.plane f.plane f.left f.right z n r
    ((f.longer h).X_mem none) ((f.longer h).Y_mem none)

end System

end QINilpotent.PaperII.Witt
