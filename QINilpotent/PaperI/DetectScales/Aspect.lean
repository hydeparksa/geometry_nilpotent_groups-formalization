module

public import QINilpotent.PaperI.DetectScales.Window

/-! Choosing the dyadic aspect just below the prescribed power loses a factor of at most two before raising to the saving exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {R t κ σ : ℝ} {a : ℚ}

noncomputable def chordGain (κ σ : ℝ) := κ/8 * σ

theorem height_large : Tendsto height atTop atTop := tendsto_rpow_atTop (by norm_num)

theorem chord_aspect (hκ : 0 < κ) (hk : κ ≤ 1/5) (hs : 0 < σ)
    (ha : a ∈ Icc (1/2 : ℚ) 1) (hR : 1 ≤ R) :
    ∃ m : ℕ, BoxRange κ (height R) (aspectAt m) (chordRadius a R (aspectAt m)) 0 ∧
      R * aspectAt m^(-σ) ≤ (2:ℝ)^σ * R^(1 - chordGain κ σ) := by
  obtain ⟨m,le,lt⟩ := exists_nat_pow_near (Real.one_le_rpow hR
    (by positivity : 0 ≤ κ/8)) (by norm_num : (1:ℝ) < 2)
  refine ⟨m,chord_window hκ hk ha hR (aspect_ge m) le,?_⟩
  have hp := aspect_pos m
  have hr := zero_lt_one.trans_le hR
  have he : R^(κ/8) ≤ aspectAt m * 2 := by simpa only [aspectAt,pow_succ] using lt.le
  have h := Real.rpow_le_rpow (by positivity) he hs.le
  rw [← Real.rpow_mul hr.le,Real.mul_rpow hp.le (by norm_num)] at h
  rw [Real.rpow_neg hp.le,chordGain,Real.rpow_sub hr,Real.rpow_one,← mul_div_assoc,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h hr.le).trans_eq (by ring)

end QINilpotent.PaperI.Geometry
