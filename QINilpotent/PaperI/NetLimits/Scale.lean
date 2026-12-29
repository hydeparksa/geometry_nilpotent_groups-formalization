module

public import QINilpotent.PaperI.NetRange.Theorem
public import QINilpotent.PaperI.WordScaling.Coordinates
public import QINilpotent.PaperI.ConeIdentification.Theorem

/-! All fixed words eventually fit at the ordinary scale. A power saving then gives convergence to zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {I : Type*} {l : Filter I} {r : I → ℝ} {k : I → ℕ} {κ ε : ℝ}

theorem fixed_fits {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hr : Tendsto r l atTop) (hg : Tendsto k l atTop) (hp : 0 < κ) (w : List V) :
    ∀ᶠ j in l, Fits (k j) (r j^(1+κ)) (w.map (fun v => r j • v)) := by
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ)),
    hg.eventually (eventually_ge_atTop w.length),
    ((tendsto_rpow_atTop hp).comp hr).eventually (eventually_ge_atTop (wordCost w))]
    with j hj hj' h
  refine ⟨by simpa only [List.length_map] using hj',?_⟩
  rw [cost_scale w hj.le,Real.rpow_add hj,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left h hj.le

theorem shrink_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : Tendsto r l atTop) (he : 0 < ε) (m : ℕ) {z : I → E}
    (h : ∀ᶠ j in l, ‖z j‖ ≤ r j^((m:ℝ)-ε)) :
    Tendsto (fun j => (r j)⁻¹ ^ m • z j) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ ((tendsto_rpow_neg_atTop he).comp hr)
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ)),h] with j hj hz
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_
  change _ = r j ^ (-ε)
  rw [sub_eq_add_neg,Real.rpow_add hj,Real.rpow_natCast,inv_pow,inv_mul_cancel_left₀ (by positivity)]

end QINilpotent.PaperI.Geometry
