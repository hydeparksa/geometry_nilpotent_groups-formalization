module

public import QINilpotent.PaperI.AreaProducts.Integral

/-! Splitting an interval integral at a prescribed point. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Regular
variable {f g : ℝ → Hilbert μ}

theorem total_add (hf : Regular f) (hg : Regular g) (t : ℝ) :
    Areas.total (fun u => f u + g u) t = Areas.total f t + Areas.total g t :=
  intervalIntegral.integral_add (hf.continuous.intervalIntegrable _ _)
    (hg.continuous.intervalIntegrable _ _)

theorem total_shift (hf : Regular f) (U : Flow μ) (s t : ℝ) :
    Areas.total (fun u => U.T s (f u)) t = U.T s (Areas.total f t) :=
  (U.T s).intervalIntegral_comp_comm (hf.continuous.intervalIntegrable _ _)

theorem total_product [IsProbabilityMeasure μ] (hf : Regular f) (x : Hilbert μ) (t : ℝ) :
    Areas.total (fun u => Areas.product x (f u)) t = Areas.product x (Areas.total f t) :=
  (hf.product_integral x _ _).symm

theorem split [IsProbabilityMeasure μ] (hf : Regular f) (hg : Regular g) (U : Flow μ)
    (s t : ℝ) (he : ∀ u, f (s+u) = U.T s (f u) + g u) :
    U.defect (Areas.total f) s t = Areas.total g t := by
  have hh : Areas.total f (s+t) =
      Areas.total f s + Areas.total (fun u => f (s+u)) t := by
    unfold Areas.total
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.continuous.intervalIntegrable _ _) (hf.continuous.intervalIntegrable _ _)).symm
  simp_rw [he] at hh
  rw [Flow.defect,hh,(hf.shift U s).total_add hg,hf.total_shift,add_sub_cancel_left,
    add_sub_cancel_left]

end Regular

end QINilpotent.PaperI.Areas
