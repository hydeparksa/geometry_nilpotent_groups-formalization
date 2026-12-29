module

public import QINilpotent.PaperI.ThresholdSelection.Radii

/-! The clipped envelope has the required two-sided ratio estimate. Clipping and selection both preserve divergence. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
namespace Selection

open Real
variable {w : ℝ → ℝ} {l : ℝ} (hw : Envelope w) (hl : 1 < l)

noncomputable def allowance (w : ℝ → ℝ) (l : ℝ) (i : ℕ) :=
  kept (fourth l) (cap w l) i ^ 2

include hw hl

theorem slow (i k : ℕ) :
    cap w l i * decay (fourth l) i k ^ 2 ≤ cap w l k := by
  have hp := zero_lt_one.trans hl
  have h := decay_pos (fourth_pos hl) i k
  have lo := decay_one (fourth_pos hl) (fourth_lt hl) i k
  refine le_min ?_ ?_
  · exact (mul_le_of_le_one_left (sq_nonneg _) (small hw hl i).2).trans (pow_le_one₀ h.le lo)
  rw [le_div_iff₀ (by positivity)]
  have he : cap w l i * decay (fourth l) i k ^ 2 * √(l^k) =
      (cap w l i * √(l^i)) / l^i * min (l^i) (l^k) := by
    rw [← kernel_min hl]
    have eq := sq_sqrt (by positivity : 0 ≤ l^i)
    field_simp
    rw [eq]
  rw [he,cap_eq hl]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ l^i))
    (by positivity)).trans ?_
  rcases le_total i k with ik|ki
  · have le := pow_le_pow_right₀ hl.le ik
    rw [min_eq_left le,div_mul_cancel₀ _ (by positivity)]
    exact hw.le (one_le_pow₀ hl.le) le
  have le := pow_le_pow_right₀ hl.le ki
  rw [min_eq_right le]
  exact (le_div_iff₀ (by positivity)).mp
    (hw.ratio (one_le_pow₀ hl.le) (one_le_pow₀ hl.le) le)

theorem clipped (div : ¬IntegrableGrowth w) : ¬Summable (fun i => cap w l i ^ 2) := by
  intro sm
  apply div
  apply (geometric_criterion hw hl).mpr
  apply sm.congr_atTop
  filter_upwards [sm.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with i hi
  have lt : w (l^i) / √(l^i) < 1 := by
    by_contra! h
    rw [cap,min_eq_left h,one_pow] at hi
    exact lt_irrefl _ hi
  have hp := zero_lt_one.trans hl
  rw [cap,min_eq_right lt.le,div_pow,sq_sqrt (by positivity),sq,term]

theorem allowance_le (i : ℕ) : allowance w l i ≤ 1 := by
  obtain ⟨hl,hu⟩ := kept_bounds (small hw hl) (fourth l) i
  exact pow_le_one₀ hl hu

theorem available (div : ¬IntegrableGrowth w) : ¬Summable (allowance w l) :=
  diverges (fourth_pos hl) (fourth_lt hl) (small hw hl) (clipped hw hl div)

end Selection

end Threshold

end QINilpotent.PaperI
