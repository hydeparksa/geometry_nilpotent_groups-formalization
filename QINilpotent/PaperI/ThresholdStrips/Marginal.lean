module

public import QINilpotent.PaperI.ThresholdStrips.Phase

/-! Each coordinate has Haar law. Measuring from a quarter turn makes inversion the desired reflection of the phase. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Phase
variable (R : ℕ → ℝ)

noncomputable def angle (i : ℕ) : G R →+ Angle where
  toFun z := z.val i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem angle_cont (i : ℕ) : Continuous (angle R i) :=
  (continuous_apply i).comp continuous_subtypeVal

theorem angle_onto (i : ℕ) (hi : 1 ≤ R i) : Function.Surjective (angle R i) := by
  intro u
  refine ⟨line R (Circle.value u * R i),?_⟩
  change ((↑(Circle.value u * R i / R i)) : Angle) = u
  rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le hi).ne',Circle.project]

noncomputable def uniform : Measure Angle :=
  ENNReal.ofReal turn⁻¹ • (volume : Measure Angle)

instance uniform_haar : uniform.IsAddHaarMeasure :=
  IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr turn_pos.out)).ne'
    ENNReal.ofReal_ne_top

instance uniform_prob : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform,smul_apply,smul_eq_mul,AddCircle.measure_univ,
      ← ENNReal.ofReal_mul (inv_pos.mpr turn_pos.out).le,
      inv_mul_cancel₀ turn_pos.out.ne',ENNReal.ofReal_one]

noncomputable def read (i : ℕ) (z : G R) :=
  Circle.value (angle R i z + (↑(Real.pi/2) : Angle))

theorem measurable_read (i : ℕ) : Measurable (read R i) :=
  Circle.measurable.comp ((angle_cont R i).measurable.add measurable_const)

theorem read_law (i : ℕ) (hi : 1 ≤ R i) :
    MeasurePreserving (read R i) (law R)
      (ENNReal.ofReal turn⁻¹ • volume.restrict (Ioc 0 turn)) := by
  have hh : MeasurePreserving (angle R i) (law R) uniform :=
    AddMonoidHom.measurePreserving (angle_cont R i) (angle_onto R i hi)
      (by rw [measure_univ,measure_univ])
  exact (Circle.law.smul_measure (ENNReal.ofReal turn⁻¹)).comp (hh.add_right _ ↑(Real.pi/2))

theorem congruent {x y : ℝ} (eq : (x : Angle) = (y : Angle)) :
    ∃ n : ℤ, x = y + n * turn := by
  have he : ((x-y : ℝ) : Angle) = 0 := by rw [AddCircle.coe_sub,eq,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff turn).mp he
  rw [zsmul_eq_mul] at hn
  exact ⟨n,by linarith⟩

theorem travel (i : ℕ) (t : ℝ) (z : G R) :
    ∃ n : ℤ, read R i (z+line R t) = read R i z + t / R i + n * turn := by
  apply congruent
  unfold read
  rw [AddCircle.coe_add,Circle.project,Circle.project,map_add,
    show angle R i (line R t) = ↑(t/R i) by rfl]
  abel

theorem reverse (i : ℕ) (z : G R) :
    ∃ n : ℤ, read R i (-z) = Real.pi - read R i z + n * turn := by
  apply congruent
  unfold read
  have hp : (↑Real.pi : Angle) = ↑(Real.pi/2) + (↑(Real.pi/2) : Angle) := by
    rw [← AddCircle.coe_add,add_halves]
  rw [AddCircle.coe_sub,Circle.project,Circle.project,map_neg,hp]
  abel

end Phase

end Threshold.Strips

end QINilpotent.PaperI
