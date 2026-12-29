module

public import QINilpotent.PaperII.WittSystem.Extend

/-! The larger system has the newly adjoined vector as its highest vector, and carries the induction data for a further enlargement. -/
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

noncomputable def step (h : Orthogonal s a b P) : System d.larger s a b (enlarge a b P) where
  r := f.longer h
  plane := h.plane
  left := mem_left _ _ _
  right := mem_right _ _ _
  middle := ⟨u+v,old_le _ _ (P.add_mem f.left f.right),by rw [f.plane.sum_square]; norm_num,
    h.across (P.add_mem f.left f.right)⟩
  regular
    | none => f.new_regular h
    | some i => f.regular i
  X
    | none => supported_wedge s (mem_right _ _ _) (old_le _ _ f.left)
    | some i => (f.X i).mono (old_le _ _)
  Y
    | none => supported_wedge s (old_le _ _ f.right) (mem_left _ _ _)
    | some i => (f.Y i).mono (old_le _ _)
  ht := by
    rintro (_|i)
    · simpa [Pattern.larger,longer] using f.new_top h
    simpa [Pattern.larger,longer] using (f.H i).kill _ h.first
  hb := by
    rintro (_|i)
    · simpa [Pattern.larger,longer] using f.new_bottom h
    simpa [Pattern.larger,longer] using (f.H i).kill _ h.second
  top
    | none => h.plane.killed' (h.across f.right)
    | some i => (f.Y i).kill _ h.first
  bot
    | none => h.plane.killed (h.across f.left)
    | some i => (f.X i).kill _ h.second
  tx := by
    rintro (_|i)
    · simpa [Pattern.larger,longer] using h.plane.lower (h.across f.left)
    simpa [Pattern.larger,longer] using h.commute (f.X i)
  ty := by
    rintro (_|i)
    · simpa [Pattern.larger,longer] using h.plane.raise (h.across f.right)
    simpa [Pattern.larger,longer] using h.commute (f.Y i)
  full := f.longer_full h

end System

end QINilpotent.PaperII.Witt
