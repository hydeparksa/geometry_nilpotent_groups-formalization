module

public import QINilpotent.PaperI.AreaReplacement.Double

/-! Defects on windows of comparable length and the cost of the boundary on doubling. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {K : ℝ≥0∞ → ℝ} {γ d : ℝ} {U : Flow μ} {A : ℝ → Hilbert μ}

namespace AlmostAdditive
variable (h : AlmostAdditive U A γ K)
include h

variable [IsFiniteMeasure μ]

theorem right_bound {t r : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r) :
    Bound (fun p => t*(K p*(t+r)^γ)) (∫ u in (0:ℝ)..t, U.defect A u r) := by
  refine Bound.segment ht (h.defect_right ht (by linarith)) fun s hs => ?_
  exact (h.split s r hs.1 (by linarith) (by linarith [hs.1])).mono fun p =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hs.1])
      (add_le_add_left hs.2 _) h.pos.le) (h.cost.nonneg p)

theorem left_bound {t r : ℝ} (ht : 1 ≤ t) (hr : 0 ≤ r) :
    Bound (fun p => r*(K p*(t+r)^γ)) (∫ u in (0:ℝ)..r, U.defect A t u) := by
  refine Bound.segment hr (h.defect_left (by linarith) hr) fun s hs => ?_
  exact (h.split t s (by linarith) hs.1 (by linarith [hs.1])).mono fun p =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hs.1])
      (add_le_add_right hs.2 _) h.pos.le) (h.cost.nonneg p)

theorem comparable {t r : ℝ} (ht : 1 ≤ t) (htr : t ≤ r) (hr : r ≤ 2*t) :
    Bound (fun p => 2*3^γ*K p*t^γ) (A t - U.window A r t) := by
  have ht' : 0 < t := by linarith
  have hr' := ht'.trans_le htr
  rw [h.exchange ht'.le hr']
  refine (((h.right_bound ht'.le (ht.trans htr)).sub (h.left_bound ht hr'.le)).scale
    (inv_nonneg.mpr hr'.le)).mono fun p => ?_
  have hi := Real.rpow_le_rpow (add_nonneg ht'.le hr'.le)
    (show t+r ≤ 3*t by linarith) h.pos.le
  rw [Real.mul_rpow (by norm_num) ht'.le] at hi
  rw [inv_mul_le_iff₀ hr',← add_mul]
  have hk := h.cost.nonneg p
  apply (mul_le_mul (show t+r ≤ 2*r by linarith)
    (mul_le_mul_of_nonneg_left hi hk) (by positivity) (by positivity)).trans_eq
  ring

theorem boundary_bound {r : ℝ} (hr : 1 ≤ r) :
    Bound (fun p => K p/2*(2*r)^γ) (U.boundary A r) := by
  have hh : 0 < r := by linarith
  refine ((h.right_bound hh.le hr).scale (show 0 ≤ (2*r)⁻¹ by positivity)).mono
    fun p => le_of_eq ?_
  rw [← two_mul]
  field_simp

theorem origin : Bound K (total A 1) := by
  simpa only [one_mul,total] using Bound.segment zero_le_one (h.interval zero_le_one) h.unit

end AlmostAdditive

end QINilpotent.PaperI.Areas
