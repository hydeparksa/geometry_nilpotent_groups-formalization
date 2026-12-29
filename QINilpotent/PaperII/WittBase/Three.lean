module

public import QINilpotent.PaperII.WittBase.Short

/-! The hyperbolic plane and an orthogonal unit vector start the induction in odd dimension. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

noncomputable def Short.system (h : Short s a b w) :
    System singlePattern s a b (enlarge a b (Submodule.span ℂ {w})) where
  r := h.simple
  plane := h.plane
  left := mem_left _ _ _
  right := mem_right _ _ _
  middle := ⟨w,old_le _ _ (Submodule.subset_span (mem_singleton _)),h.unit ▸ one_ne_zero,h.perp⟩
  regular _ := by
    intro z
    have q := h.plane.top
    have e : s.wedge b a = 0 := (smul_eq_zero.mp z).resolve_left (by norm_num)
    rw [e,Matrix.zero_mulVec] at q
    exact h.plane.ne q.symm
  X _ := supported_wedge _ (mem_right _ _ _) (old_le _ _ (Submodule.subset_span (mem_singleton _)))
  Y _ := (supported_wedge s (old_le _ _ (Submodule.subset_span (mem_singleton w)))
    (mem_left _ _ _)).scalar _
  ht _ := by
    change ((-2:ℂ) • s.wedge b a) *ᵥ a = _
    rw [Matrix.smul_mulVec,h.plane.top]
    norm_num [singlePattern]
  hb _ := by
    change ((-2:ℂ) • s.wedge b a) *ᵥ b = _
    rw [Matrix.smul_mulVec,h.plane.bottom,neg_smul,smul_neg,neg_neg]
    norm_num [singlePattern]
  top _ := by
    change ((2:ℂ) • s.wedge w a) *ᵥ a = 0
    rw [Matrix.smul_mulVec,h.plane.killed' h.perp,smul_zero]
  bot _ := h.plane.killed h.perp
  tx _ := by simpa [singlePattern,Short.simple] using h.plane.lower h.perp
  ty _ := by
    change ⁅s.wedge b a,(2:ℂ) • s.wedge w a⁆ = _
    rw [lie_smul,h.plane.raise h.perp]
    simp [singlePattern,Short.simple]
  full := h.full

end QINilpotent.PaperII.Witt
