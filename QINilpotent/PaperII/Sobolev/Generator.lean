module

public import QINilpotent.PaperII.Sobolev.Moving

/-! A weak derivative in L² is the strong derivative of the orbit.
Integrate the scalar identity on tests first, use separation, and
differentiate the resulting Hilbert-space integral. -/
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
    {u w : Square μ} {v : L}

theorem generator_weak (d : (right μ).OrbitDeriv e v u w) : WeakDerivative μ law v u w := by
  intro φ
  have der := (innerSL ℝ (test μ φ)).hasFDerivAt.comp_hasDerivAt 0 d
  have sh := moving μ law v φ u 0
  simp only [Function.comp_def,innerSL_apply_apply,shift_pair μ law] at der
  rw [shift_zero] at sh
  exact der.unique sh

theorem WeakDerivative.pair (h : WeakDerivative μ law v u w) (φ : Kernel e) (t : ℝ) :
    HasDerivAt (fun s => ⟪test μ φ,(right μ).act (e.exp (s • v)) u⟫)
      ⟪test μ φ,(right μ).act (e.exp (t • v)) w⟫ t := by
  simp only [shift_pair μ law,h _,shift_commute]
  exact moving μ law v φ u t

variable [FiniteDimensional ℝ L]

theorem WeakDerivative.integral (h : WeakDerivative μ law v u w) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, (right μ).act (e.exp (s • v)) w) =
      (right μ).act (e.exp (t • v)) u - u := by
  have ct : Continuous (fun s : ℝ => (right μ).act (e.exp (s • v)) w) :=
    ((right μ).cont w).comp (e.exp.continuous.comp (continuous_id.smul continuous_const))
  apply test_ext μ (e := e)
  intro φ
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => h.pair μ law φ s) (continuous_const.inner ct |>.intervalIntegrable _ _)
  have ex := (innerSL ℝ (test μ φ)).intervalIntegral_comp_comm
    (ct.intervalIntegrable (μ := volume) 0 t)
  simp only [innerSL_apply_apply] at ex
  rw [← ex,ft,zero_smul,e.zero,(right μ).one,inner_sub_right]

theorem WeakDerivative.generator (h : WeakDerivative μ law v u w) :
    (right μ).OrbitDeriv e v u w := by
  have ct : Continuous (fun s : ℝ => (right μ).act (e.exp (s • v)) w) :=
    ((right μ).cont w).comp (e.exp.continuous.comp (continuous_id.smul continuous_const))
  have der := intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable 0 0)
    (ct.stronglyMeasurableAtFilter _ _) ct.continuousAt
  simp only [h.integral μ law,zero_smul,e.zero,(right μ).one] at der
  simpa only [sub_add_cancel] using! der.add_const u

theorem weak_iff_generator (v : L) (u w : Square μ) :
    WeakDerivative μ law v u w ↔ (right μ).OrbitDeriv e v u w :=
  ⟨fun h => h.generator μ law,generator_weak μ law⟩

end Sobolev
end QINilpotent.PaperII
