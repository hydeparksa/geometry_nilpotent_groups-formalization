module

public import QINilpotent.PaperII.Rotations.Quaternionic

/-! Long multiplicity seven. The coefficient of the Clifford
generators vanishes on the image. Applying it once more to
the normaliser formula determines the eigenvalue there. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem System.seven_eigen (p : finrank ℝ U = 8) (r : finrank ℝ Z = 7)
    (k : s.central = ⊥) (h : A ∈ s.normaliser) : s.D A = (4 : ℝ) • A := by
  obtain ⟨L,l⟩ := h
  have t := l.residual
  rw [k,Submodule.mem_bot,sub_eq_zero] at t
  have f := l.formula
  rw [← t,r,show (1 : ℝ) + (↑(7:ℕ) : ℝ) = 4 + 4 by norm_num,
    add_smul,add_sub_cancel_right] at f
  have a := s.coeff_D A
  rw [f,map_add,map_smul,s.coeff_J,r,p] at a
  norm_num at a
  have e : (8 : ℝ) • s.coeff A = 0 := by
    linear_combination (norm := module) a
  rw [f,(smul_eq_zero.mp e).resolve_left (by norm_num),map_zero,add_zero]

theorem System.seven (c : s.compatible) (p : finrank ℝ U = 8) (r : finrank ℝ Z = 7)
    (k : s.central = ⊥) : s.image = s.normaliser ∧ s.image = s.products := by
  have e : s.image = s.normaliser := by
    refine le_antisymm (s.image_le c) ?_
    rintro A ⟨L,h⟩
    exact s.of_eigen h.short (by norm_num : (4 : ℝ) ≠ 0) (s.seven_eigen p r k ⟨_,h⟩)
  exact ⟨e,by rw [e,s.decompose,k,bot_sup_eq]⟩

end QINilpotent.PaperII.Rotations
