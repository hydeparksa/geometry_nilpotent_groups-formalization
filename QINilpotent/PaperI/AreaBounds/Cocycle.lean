module

public import QINilpotent.PaperI.AreaBounds.Flow

/-! Exchanging the length of a stationary integral with a translation. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Flow
variable (U : Flow μ)

theorem shift (s t : ℝ) (x : Hilbert μ) :
    U.primitive t (U.T s x) = U.T s (U.primitive t x) := by
  unfold primitive
  rw [← (U.T s).intervalIntegral_comp_comm ((U.continuous x).intervalIntegrable _ _)]
  simp_rw [← U.add,add_comm s]

theorem cocycle (s t : ℝ) (x : Hilbert μ) :
    U.primitive (s+t) x = U.primitive s x + U.T s (U.primitive t x) := by
  unfold primitive
  rw [← (U.T s).intervalIntegral_comp_comm ((U.continuous x).intervalIntegrable _ _)]
  simp_rw [← U.add]
  rw [intervalIntegral.integral_comp_add_left (fun u => U.T u x),add_zero]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((U.continuous x).intervalIntegrable _ _) ((U.continuous x).intervalIntegrable _ _)).symm

theorem exchange (s t : ℝ) (x : Hilbert μ) :
    U.primitive t x - U.primitive t (U.T s x) =
      U.primitive s x - U.T t (U.primitive s x) := by
  have hh := congrArg (fun u => U.primitive u x) (add_comm s t)
  rw [U.cocycle, U.cocycle t,← U.shift] at hh
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,hh,add_comm])

theorem segment (s t : ℝ) (x : Hilbert μ) :
    (∫ u in s..t, U.T u x) = U.T s (U.primitive (t-s) x) := by
  have h := U.cocycle s (t-s) x
  rw [add_sub_cancel] at h
  exact add_left_cancel ((intervalIntegral.integral_add_adjacent_intervals
    ((U.continuous x).intervalIntegrable 0 s) ((U.continuous x).intervalIntegrable s t)).trans h)

end Flow

end QINilpotent.PaperI.Areas
