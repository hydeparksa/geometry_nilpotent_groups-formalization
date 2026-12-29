module

public import QINilpotent.PaperII.Sobolev.Test

/-! Differentiate a translated test against an L² vector. On each
bounded interval the derivative is dominated by the absolute value
of that vector on a single compact set, times a fixed constant. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Sobolev
open OrthogonalAction

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ] [LocallyCompactSpace G]
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : smoothLaw e)

omit [SecondCountableTopology G] [IsMulRightInvariant μ] in
theorem moving (v : L) (φ : Kernel e) (u : Square μ) (t : ℝ) :
    HasDerivAt (fun s => ⟪test μ (Weak.shift law v s φ),u⟫)
      (-⟪test μ (Weak.shift law v t (testField law univ v φ)),u⟫) t := by
  simpa only [inner_test] using!
    moving_local law v φ ((Lp.memLp u).locallyIntegrable (by norm_num)) t

theorem shift_pair (v : L) (φ : Kernel e) (u : Square μ) (t : ℝ) :
    ⟪test μ φ,(right μ).act (e.exp (t • v)) u⟫ = ⟪test μ (Weak.shift law v t φ),u⟫ := by
  rw [inner_test,inner_test]
  refine (integral_congr_ae ((right_ae μ (e.exp (t • v)) u).mono fun x hx =>
    congrArg (fun r : ℝ => φ.val x * r) hx)).trans ?_
  simpa only [Weak.shift_val,undo] using
    (integral_mul_right_eq_self (μ := μ) (fun y => (Weak.shift law v t φ).val y * u y)
      (e.exp (t • v)))

end Sobolev
end QINilpotent.PaperII
