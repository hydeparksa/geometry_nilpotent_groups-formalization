module

public import QINilpotent.PaperII.NeutralGroup.Average

/-! A critical orthogonal map commuting with the generators is
the identity in the complex and quaternionic cases. A negative
unit would supply a second one on its own Clifford line. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}

variable {s : System U Z} {R : Module.End ℝ U}

theorem System.central_symmetric (m : s.short.Critical R s.central)
    (c : ∀ z, Commute R (s.J z)) : R * R = 1 := by
  obtain ⟨S,o,e,g⟩ := m.iso.inverse
  have t : R - S ∈ s.central := by
    refine s.central_iff.mpr ⟨m.iso.skew e,fun z => ?_⟩
    have k : S * s.J z = s.J z * S := by
      calc
        S * s.J z = S * s.J z * (R * S) := by rw [e,mul_one]
        _ = s.J z * S := by
          rw [← mul_assoc,mul_assoc S (s.J z),← (c z).eq,← mul_assoc,g,one_mul]
    show (R - S) * s.J z = s.J z * (R - S)
    rw [sub_mul,mul_sub,k,(c z).eq]
  rw [← m.symmetric o t] at e
  exact e

theorem System.central_critical (m : s.short.Critical R s.central)
    (c : ∀ z, Commute R (s.J z)) (a : s.long.dot z z = 1)
    (k : ∀ A ∈ s.short.skew, s.average A ∈ s.central) : R = 1 := by
  by_contra n
  have e := s.central_symmetric m c
  obtain ⟨u,h,f⟩ := s.short.negative_unit e n
  let v := s.J z u
  have g : R v = -v := by
    unfold v
    rw [← mul_apply_eq_comp,(c z).eq,mul_apply_eq_comp,f,map_neg]
  have o : s.short.dot u v = 0 := s.short.perp (s.skew z) u
  have j : s.short.dot v v = 1 := by
    unfold v
    rw [s.skew z _ _,← mul_apply_eq_comp,s.square a,LinearMap.neg_apply,one_apply_eq_self,
      map_neg,neg_neg,h]
  have b : s.short.plane u v * R = -s.short.plane u v := by
    apply LinearMap.ext
    intro w
    rw [mul_apply_eq_comp,LinearMap.neg_apply,s.short.plane_apply,s.short.plane_apply,
      ← m.iso.transpose e u,← m.iso.transpose e v,f,g,map_neg,LinearMap.neg_apply,
      map_neg,LinearMap.neg_apply,neg_smul,neg_smul,neg_sub_neg,neg_sub]
  exact s.average_ne h j o
    (m.obstruction (k _ (s.short.plane_skew u v)) (s.average_negative c b))

end QINilpotent.PaperII.Rotations
