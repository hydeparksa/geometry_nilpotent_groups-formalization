module

public import QINilpotent.PaperII.Rotations.Lift

/-! The rotation operator on the normaliser. Keeping the
induced long action in the formula separates the centraliser
from the infinitesimal rotations of the long space. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

variable {s}

theorem System.Acts.term (h : s.Acts A L) (a : Z) (u : s.long.dot a a = 1) :
    s.J a * A * s.J a = s.J a * s.J (L a) - A := by
  rw [mul_assoc,sub_eq_iff_eq_add.mp (h.action a),mul_add,← mul_assoc (s.J a) (s.J a),
    s.square u,neg_one_mul,sub_eq_add_neg]

theorem System.Acts.formula (h : s.Acts A L) :
    s.D A = ((1 : ℝ) + finrank ℝ Z) • A - (4 : ℝ) • s.lift L + s.J (s.coeff A) := by
  rw [s.D_apply,System.lift,smul_inv_smul₀ (by norm_num : (4 : ℝ) ≠ 0)]
  simp only [h.term _ (s.long.unit _),Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,add_smul,one_smul]
  abel

variable (s)

theorem System.D_central (h : A ∈ s.central) :
    s.D A = ((1 : ℝ) + finrank ℝ Z) • A + s.J (s.coeff A) := by
  have t := System.Acts.formula (s := s) (A := A) (L := 0) h
  simpa [System.lift] using t

theorem System.central_orthogonal (r : finrank ℝ Z ≠ 1) (h : A ∈ s.central) :
    s.coeff A = 0 := by
  have t := s.coeff_D A
  rw [s.D_central h,map_add,map_smul,s.coeff_J] at t
  have e : (2 * ((finrank ℝ Z : ℝ) - 1)) • s.coeff A = 0 := by
    linear_combination (norm := module) t
  exact (smul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero
    (sub_ne_zero.mpr (by exact_mod_cast r)))

end QINilpotent.PaperII.Rotations
