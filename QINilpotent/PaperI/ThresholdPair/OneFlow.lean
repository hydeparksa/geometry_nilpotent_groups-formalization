module

public import QINilpotent.PaperI.ThresholdPair.Bounds

/-! Paper I §20, eq:oneflow. The same integration by parts controls each increment of the series and the error after stopping it. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
variable {w z : ℝ → ℝ} {a b r : ℝ} {M : Space S}
variable (hw : Envelope w) (hz : Envelope z) (hu : Growth e S Y u w a)
    (hv : Growth e S Y v z b)

include hS hv

theorem parts {x y : E} (d : S.HasD e Y x y) (hr : 1 ≤ r) :
    |⟪x,v⟫| ≤ ‖x‖ * (b * z r / r) + ‖y‖ * (b * z r) := by
  have eq := d.skew (approx_deriv hS Y v (zero_lt_one.trans_le hr))
  rw [inner_sub_right] at eq
  have h : ⟪x,v⟫ = ⟪x,defect e S Y v r⟫ - ⟪y,approx e S Y v r⟫ := by linarith
  rw [h]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hv.error hr) (norm_nonneg _))
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hv.bound hr) (norm_nonneg _))

include hu hw hz

theorem oneflow (M : Space S) (hr : 1 ≤ r) :
    |⟪M.P (approx e S Y u (2*r) - approx e S Y u r),v⟫| ≤
      5 * a * b * term w z r := by
  have pos := zero_lt_one.trans_le hr
  have d := ((approx_deriv (e := e) hS Y u (show 0 < 2*r by positivity)).sub
    (approx_deriv hS Y u pos)).proj M
  refine (parts hS hv d hr).trans ?_
  have hb := hv.nonneg hz
  have zz := hz.pos hr
  exact (add_le_add (mul_le_mul_of_nonneg_right (hu.jump hw M hr) (by positivity))
    (mul_le_mul_of_nonneg_right (hu.jump_error hw M hr) (by positivity))).trans_eq
      (by unfold term; ring)

omit hw in
theorem stop {p : E} (d : S.HasD e Y p (M.P u)) (hr : 1 ≤ r) :
    |⟪M.P (approx e S Y u r),v⟫ - ⟪p,v⟫| ≤ (2*a*w r+‖p‖) * (b * z r / r) := by
  have pos := zero_lt_one.trans_le hr
  have k := ((approx_deriv hS Y u pos).proj M).sub d
  rw [map_sub,sub_sub_cancel_left] at k
  rw [← inner_sub_left]
  refine (parts hS hv k hr).trans ?_
  have hb := hv.nonneg hz
  have zz := hz.pos hr
  have h₁ := (norm_sub_le (M.P (approx e S Y u r)) p).trans
    (add_le_add_left ((proj_norm M _).trans (hu.bound hr)) _)
  have h₂ : ‖-M.P (defect e S Y u r)‖ ≤ a*w r/r := by
    rw [norm_neg]
    exact (proj_norm M _).trans (hu.error hr)
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_right h₂ (by positivity))).trans_eq (by ring)

end Threshold

end QINilpotent.PaperI
