module

public import QINilpotent.PaperI.ListSquare.Shift

/-! Powers of scalar fields and the moment convention used in transfer. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y H Z : Ω → ℝ} {a b C : ℝ} {p : ℝ≥0∞}

theorem HasMoments.abs (h : HasMoments μ X) : HasMoments μ (fun ω => |X ω|) :=
  fun p ht => (h p ht).norm

theorem HasMoments.scale (h : HasMoments μ X) (c : ℝ) :
    HasMoments μ (fun ω => c * X ω) :=
  fun p ht => (h p ht).const_smul c

theorem HasMoments.mul (h : HasMoments μ X) (k : HasMoments μ Y) :
    HasMoments μ (fun ω => X ω * Y ω) := h.smul k

theorem HasMoments.rpow_abs (h : HasMoments μ X) (ha : 0 < a) :
    HasMoments μ (fun ω => |X ω| ^ a) := by
  intro p ht
  have n : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have e := (h (p * ENNReal.ofReal a) (ENNReal.mul_ne_top ht ENNReal.ofReal_ne_top)).norm_rpow_div
    (Or.inr n) ENNReal.ofReal_ne_top
  rw [ENNReal.mul_div_cancel_right n ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ha.le] at e
  exact e

theorem HasMoments.rpow (h : HasMoments μ X) (ha : 0 < a) (x : ∀ ω, 0 ≤ X ω) :
    HasMoments μ (fun ω => X ω ^ a) := by
  simpa only [abs_of_nonneg (x _)] using h.rpow_abs ha

theorem HasMoments.integrable [IsFiniteMeasure μ] (h : HasMoments μ X) : Integrable X μ :=
  (h 1 (by simp)).integrable le_rfl

theorem lp_to_integral (h : HasMoments μ X) (x : ∀ ω, 0 ≤ X ω)
    (hp : 0 < p.toReal) :
    lpNorm X p μ ^ p.toReal = ∫ ω, X ω ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have ht : p ≠ ∞ := by rintro rfl; simp at hp
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ht h.meas,
    Real.rpow_inv_rpow (integral_nonneg (fun _ => by positivity)) hp.ne']
  simp_rw [Real.norm_of_nonneg (x _)]

theorem lp_to_square (h : HasMoments μ X) : lpNorm X 2 μ ^ 2 = ∫ ω, X ω ^ 2 ∂μ := by
  have e := lp_to_integral h.abs (fun _ => abs_nonneg _) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [show lpNorm (fun ω => |X ω|) 2 μ = lpNorm X 2 μ from lpNorm_abs h.meas _] at e
  simpa using e

end QINilpotent.PaperI.Scaling
