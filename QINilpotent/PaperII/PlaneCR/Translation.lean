module

public import QINilpotent.PaperII.Graph.Flat
public import QINilpotent.PaperII.Area.Conclusion
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! On a commuting horizontal plane, varying the base point of
a translated test differentiates only its smooth factor. We use
the real and imaginary axes of the parameter plane in this order. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneCR
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Graph
open Complex

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {x y : G} {z u : ℂ} {s U W K : Set G} {R : ℝ} {a : G → ℝ}

noncomputable def slide (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (a : G → ℝ) (z : ℂ) (x : G) := a (sheet e i T x (-z))

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] in
theorem zero (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V) (x : G) :
    sheet e i T x 0 = x := by simp [sheet,e.zero]

omit [FiniteDimensional ℝ V] in
theorem add (h : Flat e i T) (law : smoothLaw e) (x : G) (z u : ℂ) :
    sheet e i T (sheet e i T x z) u = sheet e i T x (z+u) := by
  simp only [sheet,map_add,Graph.exp_add law (h z u),mul_assoc]

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] in
theorem slide_smooth (law : smoothLaw e) (t : Weak.smooth e a)
    (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V) (z : ℂ) :
    Weak.smooth e (slide e i T a z) := law.right t _

noncomputable def linear (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V) :=
  i.toContinuousLinearMap.comp T

noncomputable def rate (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (a : G → ℝ) (z : ℂ) (x : G) :=
  (gradient e (slide e i T a z) x).comp (-(linear i T))

omit [IsTopologicalGroup G] in
theorem rate_cont (law : smoothLaw e) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (t : Weak.smooth e a) (z : ℂ) : Continuous (rate e i T a z) :=
  (((slide_smooth law t i T z).gradient law).continuous).clm_comp continuous_const

theorem derivative (h : Flat e i T) (law : smoothLaw e)
    (t : Weak.smooth e a) (z : ℂ) (x : G) :
    HasFDerivAt (fun w => slide e i T a w x) (rate e i T a z x) z := by
  have b := law.translate (slide_smooth law t i T z) x
  have d : HasFDerivAt (fun w => linear i T z - linear i T w) (-(linear i T)) z :=
    (linear i T).hasFDerivAt.const_sub _
  have f := (b.differentiable (by simp) _).hasFDerivAt.comp z d
  rw [sub_self] at f
  refine f.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  change a (sheet e i T x (-w)) = slide e i T a z (x * e.exp (linear i T z - linear i T w))
  rw [← map_sub]
  change _ = a (sheet e i T (sheet e i T x (z-w)) (-z))
  rw [add h law,show z-w + -z = -w by abel]

end QINilpotent.PaperII.PlaneCR
