module

public import QINilpotent.PaperII.WittCoordinates.Nodes

/-! For either attachment the ordinary Witt system and the corresponding first coordinate give the input line of the matrix model. -/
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
variable {q m : ℕ} (f : System d s a b P) (p : q*m = 2)

def indexed : Chevalley ℂ ((d.finalMatrix q m p).base none) (Matrix I I ℂ) where
  X := f.r.X ∘ index J
  Y := f.r.Y ∘ index J
  H := f.r.H ∘ index J
  hh _ _ := f.r.hh _ _
  hx i j := by rw [d.base_entry]; exact f.r.hx _ _
  hy i j := by rw [d.base_entry]; exact f.r.hy _ _
  xy i j := by
    simp only [Function.comp_apply,f.r.xy,(index J).injective.eq_iff]

theorem indexed_generated : (f.indexed p).generated = f.r.generated := by
  simp only [Chevalley.generated,indexed,(index J).surjective.range_comp]

theorem line (f : System d s a b ⊤) (p : q*m = 2) :
    Line s (f.indexed p) a (q:ℂ) where
  ordinary := by rw [indexed_generated,f.ordinary]
  regular _ := f.regular _
  marked := by
    obtain ⟨i,n⟩ := d.marked
    have h : q ≠ 0 := by intro z; simp [z] at p
    exact ⟨⟨some i,by simp⟩,mul_ne_zero h n⟩
  ne := f.plane.ne
  high _ := f.top _
  weight i := by
    have h : q ≠ 0 := by intro z; simp [z] at p
    rw [d.new_label,Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h)]
    exact f.ht _

end System

end QINilpotent.PaperII.Witt
