module

public import QINilpotent.PaperI.ThresholdPair.Average
public import QINilpotent.PaperI.ThresholdEnvelope.Basic

/-! Bounds for the approximate primitive and the endpoint error. Nonnegative flow times suffice. -/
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

def Growth (e : ExpChart G L) (S : Action G E) (Y : L) (v : E) (w : ℝ → ℝ) (a : ℝ) :=
  ∀ r : ℝ, 1 ≤ r → ∀ t ∈ Icc (0:ℝ) r, ‖inc e S Y v t‖ ≤ a * w r

namespace Growth

variable (h : Growth e S Y v w a)

include h

omit [CompleteSpace E] in
theorem nonneg (hw : Envelope w) : 0 ≤ a :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 1 le_rfl 0 ⟨le_rfl,zero_le_one⟩))
    (hw.pos le_rfl)

omit [CompleteSpace E] in
theorem bound (hr : 1 ≤ r) : ‖approx e S Y v r‖ ≤ a * w r := by
  have pos := zero_lt_one.trans_le hr
  have hh : ∀ t ∈ uIoc (0:ℝ) r, ‖inc e S Y v t‖ ≤ a * w r := by
    rw [uIoc_of_le pos.le]
    exact fun _ ht => h r hr _ ⟨ht.1.le,ht.2⟩
  have k := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [approx,norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
  rw [sub_zero,abs_of_pos pos,mul_comm] at k
  exact (inv_mul_le_iff₀ pos).mpr k

omit [CompleteSpace E] in
theorem error (hr : 1 ≤ r) : ‖defect e S Y v r‖ ≤ a * w r / r := by
  have pos := zero_lt_one.trans_le hr
  rw [defect,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h r hr _ ⟨pos.le,le_rfl⟩) (by positivity)

theorem jump (hw : Envelope w) (M : Space S) (hr : 1 ≤ r) :
    ‖M.P (approx e S Y v (2*r) - approx e S Y v r)‖ ≤ 3 * a * w r := by
  refine (proj_norm _ _).trans ((norm_sub_le _ _).trans ?_)
  have ha := h.nonneg hw
  linarith [h.bound hr,h.bound (by linarith : 1 ≤ 2*r),
    mul_le_mul_of_nonneg_left (hw.twice hr) ha]

theorem jump_error (hw : Envelope w) (M : Space S) (hr : 1 ≤ r) :
    ‖M.P ((v - defect e S Y v (2*r)) - (v - defect e S Y v r))‖ ≤ 2 * a * w r / r := by
  rw [sub_sub_sub_cancel_left]
  refine (proj_norm _ _).trans ((norm_sub_le _ _).trans ?_)
  have h₂ : 1 ≤ 2*r := by linarith
  have hh : a * w (2*r) / (2*r) ≤ a * w r / r := by
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hw.ratio hr h₂ (by linarith)) (h.nonneg hw)
  exact (add_le_add (h.error hr) ((h.error h₂).trans hh)).trans_eq (by ring)

end Growth

end Threshold

end QINilpotent.PaperI
