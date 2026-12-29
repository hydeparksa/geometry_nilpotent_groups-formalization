module

public import QINilpotent.PaperI.ThresholdEnvelope.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.SuccPred.IntervalSucc

/-! Comparison of the integral with the two endpoint values on a geometric interval. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology


namespace Threshold
variable {w : ℝ → ℝ} {a b C : ℝ}
variable {l : ℝ} (hw : Envelope w) (hl : 1 < l)

noncomputable def density (w : ℝ → ℝ) (r : ℝ) := w r ^ 2 / r ^ 2

def IntegrableGrowth (w : ℝ → ℝ) := IntegrableOn (density w) (Ici 1) volume

theorem density_nonneg (w : ℝ → ℝ) (x : ℝ) : 0 ≤ density w x := by unfold density; positivity

include hw
theorem Envelope.decreasing : AntitoneOn (density w) (Ici 1) := by
  intro x hx y hy le
  have pos := div_nonneg (hw.pos hy).le (zero_le_one.trans (show 1 ≤ y from hy))
  rw [density,density,← div_pow,← div_pow]
  exact pow_le_pow_left₀ pos (hw.ratio hx hy le) _

theorem Envelope.local_int (ha : 1 ≤ a) : IntegrableOn (density w) (Ico a b) volume :=
  (AntitoneOn.integrableOn_isCompact isCompact_Icc
    (hw.decreasing.mono (show Icc a b ⊆ Ici 1 from fun _ hx => ha.trans hx.1))).mono_set
    Ico_subset_Icc_self

include hl

theorem geometric_piece (ha : 1 ≤ a) :
    (l-1)/l * term w w (l*a) ≤ (∫ x in Ico a (l*a), density w x) ∧
    (∫ x in Ico a (l*a), density w x) ≤ (l-1) * term w w a := by
  have pos := zero_lt_one.trans hl
  have pa := zero_lt_one.trans_le ha
  have le : a ≤ l*a := le_mul_of_one_le_left pa.le hl.le
  have hh (t : ℝ) : (∫ _ : ℝ in Ico a (l*a), density w t) = (l*a-a) * density w t := by
    rw [setIntegral_const,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr le),smul_eq_mul]
  have low (x : ℝ) (hx : x ∈ Ico a (l*a)) : density w (l*a) ≤ density w x :=
    hw.decreasing (ha.trans hx.1) (ha.trans le) hx.2.le
  have high (x : ℝ) (hx : x ∈ Ico a (l*a)) : density w x ≤ density w a :=
    hw.decreasing ha (ha.trans hx.1) hx.1
  constructor
  · have h := setIntegral_mono_on (integrableOn_const) (hw.local_int ha) measurableSet_Ico low
    rw [hh] at h
    refine le_trans (le_of_eq ?_) h
    unfold term density
    field_simp
  have h := setIntegral_mono_on (hw.local_int ha) (integrableOn_const) measurableSet_Ico high
  rw [hh] at h
  refine h.trans_eq ?_
  unfold term density
  field_simp

end Threshold

end QINilpotent.PaperI
