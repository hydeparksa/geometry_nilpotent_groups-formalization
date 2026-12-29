module

public import QINilpotent.PaperI.AreaReplacement.Defect

/-! Two integrated defects for an interval and a moving window. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def total (A : ℝ → Hilbert μ) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, A u

noncomputable def Flow.window (U : Flow μ) (A : ℝ → Hilbert μ) (r t : ℝ) :=
  r⁻¹ • (U.primitive t (A r) + total A r - U.T t (total A r))

variable {K : ℝ≥0∞ → ℝ} {γ d : ℝ} {U : Flow μ} {A : ℝ → Hilbert μ}

namespace AlmostAdditive
variable (h : AlmostAdditive U A γ K)
include h

theorem right {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (∫ u in (0:ℝ)..t, U.defect A u r) =
      total A (t+r) - total A r - total A t - U.primitive t (A r) := by
  unfold Flow.defect total Flow.primitive
  rw [intervalIntegral.integral_sub ((h.translated ht hr).sub (h.interval ht))
      ((U.continuous (A r)).intervalIntegrable _ _),
    intervalIntegral.integral_sub (h.translated ht hr) (h.interval ht),
    intervalIntegral.integral_comp_add_right A,zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (h.interval hr)
      ((h.interval hr).symm.trans (h.interval (add_nonneg ht hr))),add_sub_cancel_left]

theorem left {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (∫ u in (0:ℝ)..r, U.defect A t u) =
      total A (t+r) - total A t - r • A t - U.T t (total A r) := by
  have hi : IntervalIntegrable (fun u => U.T t (A u)) volume 0 r :=
    ⟨(U.T t).integrable_comp (h.interval hr).1, (U.T t).integrable_comp (h.interval hr).2⟩
  simp only [Flow.defect,add_comm t,total]
  rw [intervalIntegral.integral_sub ((h.translated hr ht).sub intervalIntegrable_const) hi,
    intervalIntegral.integral_sub (h.translated hr ht) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, (U.T t).intervalIntegral_comp_comm (h.interval hr),
    intervalIntegral.integral_comp_add_right A,zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (h.interval ht)
      ((h.interval ht).symm.trans (h.interval (add_nonneg hr ht))),add_sub_cancel_left]

theorem exchange {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    A t - U.window A r t =
      r⁻¹ • ((∫ u in (0:ℝ)..t, U.defect A u r) -
        (∫ u in (0:ℝ)..r, U.defect A t u)) := by
  rw [h.right ht hr.le, h.left ht hr.le, Flow.window]
  apply (smul_right_injective (Hilbert μ) hr.ne')
  change r • (_-_) = r • _
  rw [smul_sub,smul_inv_smul₀ hr.ne',smul_inv_smul₀ hr.ne']
  abel

end AlmostAdditive

end QINilpotent.PaperI.Areas
