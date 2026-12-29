module

public import QINilpotent.PaperI.AreaBounds.Moment

/-! A uniform moment estimate survives averaging on any bounded interval. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Bound
variable [IsFiniteMeasure μ] {K : ℝ≥0∞ → ℝ} {a b : ℝ} {f : ℝ → Hilbert μ}

theorem average (hab : a < b) (hi : IntervalIntegrable f volume a b)
    (h : ∀ s ∈ Icc a b, Bound K (f s)) :
    Bound K ((b-a)⁻¹ • ∫ s in a..b, f s) := by
  refine of_level (fun p hp ht => ?_)
    (fun p hp ht => (positive _ _).trans ((h a (left_mem_Icc.mpr hab.le)).le p hp ht))
  have hm := (level_convex (M := K p) (le_trans (by norm_num) hp)).set_average_mem level_closed
    (μ := volume) (t := Ioc a b) (f := f)
    (by simpa using hab) (by simp)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      (h s ⟨hs.1.le,hs.2⟩).level hp ht) hi.1
  rw [intervalIntegral.integral_of_le hab.le]
  simpa [setAverage_eq, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hm

theorem integral (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (h : ∀ s ∈ Icc a b, Bound K (f s)) :
    Bound (fun p => (b-a)*K p) (∫ s in a..b, f s) := by
  rcases hab.eq_or_lt with rfl | hl
  · simpa using (zero (μ := μ))
  · have hh := (average hl hi h).scale (sub_nonneg.mpr hl.le)
    rwa [smul_inv_smul₀ (ne_of_gt (sub_pos.mpr hl))] at hh

theorem segment (hb : 0 ≤ b) (hi : IntervalIntegrable f volume 0 b)
    (h : ∀ s ∈ Icc 0 b, Bound K (f s)) :
    Bound (fun p => b*K p) (∫ s in (0:ℝ)..b, f s) := by
  simpa only [sub_zero] using integral hb hi h

end Bound

end QINilpotent.PaperI.Areas
