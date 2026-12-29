module

public import QINilpotent.PaperII.WittBase.Fork

/-! The two commuting triples in the four-dimensional initial system. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

def doublePattern : Pattern Bool where
  A := ⟨fun _ _ => 0,fun _ _ => id⟩
  mark _ := 1
  first _ := 1
  binary _ := .inr rfl
  support _ := Iff.rfl
  marked := ⟨false,one_ne_zero⟩

namespace Fork

noncomputable def simple (h : Fork s a b u v) : Chevalley ℂ doublePattern.A (Matrix I I ℂ) where
  X i := if i then s.wedge b v else s.wedge b u
  Y i := if i then s.wedge u a else s.wedge v a
  H i := if i then s.wedge u v - s.wedge b a else s.wedge v u - s.wedge b a
  hh := by
    rintro (_|_) (_|_)
    · exact lie_self _
    · exact h.commute
    · exact h.flip.commute
    exact lie_self _
  hx := by
    rintro (_|_) (_|_) <;>
      simp only [doublePattern,Datum.entry,Bool.false_eq_true,ite_false,ite_true,
        Bool.true_eq_false,Int.cast_ofNat,Nat.cast_zero,Int.cast_zero,neg_zero,zero_smul]
    · exact h.hx
    · exact h.hx_other
    · exact h.flip.hx_other
    exact h.flip.hx
  hy := by
    rintro (_|_) (_|_) <;>
      simp only [doublePattern,Datum.entry,Bool.false_eq_true,ite_false,ite_true,
        Bool.true_eq_false,Int.cast_ofNat,Nat.cast_zero,Int.cast_zero,neg_zero,zero_smul]
    · exact h.hy
    · exact h.hy_other
    · exact h.flip.hy_other
    exact h.flip.hy
  xy := by
    rintro (_|_) (_|_)
    · exact h.xy
    · exact h.xy_other
    · exact h.flip.xy_other
    exact h.flip.xy

theorem diagonals (h : Fork s a b u v) :
    s.wedge b a ∈ h.simple.generated ∧ s.wedge v u ∈ h.simple.generated := by
  let B := h.simple.generated
  have p : s.wedge v u - s.wedge b a ∈ B := h.simple.H_mem false
  have q : s.wedge u v - s.wedge b a ∈ B := h.simple.H_mem true
  rw [s.wedge_swap v u] at q
  have e : (-2:ℂ) • s.wedge b a ∈ B := by
    rw [show (-2:ℂ) • s.wedge b a =
      (s.wedge v u - s.wedge b a) + (-s.wedge v u - s.wedge b a) by module]
    exact B.add_mem p q
  have f := (B.toSubmodule.smul_mem_iff (neg_ne_zero.mpr (two_ne_zero (α := ℂ)))).mp e
  have g := B.add_mem p f
  rw [sub_add_cancel] at g
  exact ⟨f,g⟩

end Fork

end QINilpotent.PaperII.Witt
