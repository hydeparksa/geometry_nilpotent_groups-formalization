module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import QINilpotent.PaperI.MovingSmooth.Test

/-! The law of a random point chosen according to a smooth compact probability density. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {X L : Type*} [Group X] [MetricSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart X L}
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsHaarMeasure μ]

noncomputable def density (χ : Mollifier e μ) : ProbabilityMeasure X :=
  ⟨μ.withDensity (fun x => ENNReal.ofReal (χ.test.val x)), by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((test_cont χ.test).integrable_of_hasCompactSupport (test_compact χ.test))
        (Eventually.of_forall χ.nonneg),χ.mass,ENNReal.ofReal_one]⟩

theorem density_apply (χ : Mollifier e μ) (f : X → ℝ) :
    (∫ x, f x ∂(density μ χ : Measure X)) = test μ χ.test f := by
  rw [density,ProbabilityMeasure.coe_mk,integral_withDensity_eq_integral_toReal_smul
    (test_cont χ.test).measurable.ennreal_ofReal (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (χ.nonneg _),smul_eq_mul,test]

end QINilpotent.PaperI.Moving
