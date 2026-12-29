module

public import QINilpotent.PaperII.WittBase.TwoPairs

/-! Two hyperbolic planes start the induction in even dimension. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

namespace Fork
variable (h : Fork s a b u v)

theorem full : Full s h.simple.generated (enlarge a b (enlarge u v ⊥)) := by
  let B := h.simple.generated
  have t (z : I → ℂ) : ∀ x ∈ (⊥ : Submodule ℂ (I → ℂ)), s.wedge z x ∈ B := by
    intro x g
    rw [show x = 0 from g,wedge_zero]; exact B.zero_mem
  have r : Full s B ⊥ := fun x _ => t x
  exact enlarge_full (enlarge_full r h.diagonals.2 (t u) (t v)) h.diagonals.1
    (fun _ m => mixed (swap_mem (h.simple.Y_mem true)) (swap_mem (h.simple.Y_mem false)) (t a) m)
    (fun _ m => mixed (h.simple.X_mem false) (h.simple.X_mem true) (t b) m)

omit [DecidableEq I] in
include h in
theorem regular : s.wedge v u - s.wedge b a ≠ 0 := by
  intro e
  have t : (s.wedge v u - s.wedge b a) *ᵥ a = -a := by
    rw [Matrix.sub_mulVec,h.ab.diagonal,h.plane.top,zero_sub]
  rw [e,Matrix.zero_mulVec] at t
  exact neg_ne_zero.mpr h.plane.ne t.symm

noncomputable def system : System doublePattern s a b (enlarge a b (enlarge u v ⊥)) where
  r := h.simple
  plane := h.plane
  left := mem_left _ _ _
  right := mem_right _ _ _
  middle := by
    refine ⟨u+v,old_le _ _ (Submodule.add_mem _ (mem_left _ _ _) (mem_right _ _ _)),
      by rw [h.old.sum_square]; norm_num,?_⟩
    exact ⟨by rw [s.form_add,h.fst.left,h.snd.left,zero_add],
      by rw [s.form_add,h.fst.right,h.snd.right,zero_add]⟩
  regular
    | false => h.regular
    | true => h.flip.regular
  X
    | false => supported_wedge _ (mem_right _ _ _) (old_le _ _ (mem_left _ _ _))
    | true => supported_wedge _ (mem_right _ _ _) (old_le _ _ (mem_right _ _ _))
  Y
    | false => supported_wedge _ (old_le _ _ (mem_right _ _ _)) (mem_left _ _ _)
    | true => supported_wedge _ (old_le _ _ (mem_left _ _ _)) (mem_left _ _ _)
  ht := by
    rintro (_|_) <;>
      simp [simple,doublePattern,Matrix.sub_mulVec,h.ab.diagonal,h.flip.ab.diagonal,h.plane.top]
  hb := by
    rintro (_|_) <;>
      simp [simple,doublePattern,Matrix.sub_mulVec,h.bb.diagonal,h.flip.bb.diagonal,h.plane.bottom]
  top
    | false => h.plane.killed' h.snd
    | true => h.plane.killed' h.fst
  bot
    | false => h.plane.killed h.fst
    | true => h.plane.killed h.snd
  tx := by
    rintro (_|_) <;> simp [simple,doublePattern,h.plane.lower h.fst,h.plane.lower h.snd]
  ty := by
    rintro (_|_) <;> simp [simple,doublePattern,h.plane.raise h.fst,h.plane.raise h.snd]
  full := h.full

end Fork

end QINilpotent.PaperII.Witt
