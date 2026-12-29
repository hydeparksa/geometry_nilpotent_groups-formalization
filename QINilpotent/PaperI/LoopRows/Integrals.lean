module

public import QINilpotent.PaperI.LoopRows.Difference

/-! Integrating along one physical arm. Incoming values remain outside every integral. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable (b : Coordinates T ι) (h : Equations R e X A)

variable [IsTopologicalGroup G]

omit [FiniteDimensional ℝ U] [IsProbabilityMeasure μ] in
theorem regular_line {f : G → Hilbert μ} (r : Areas.Regular f) (e : ExpChart G L)
    (X : L) (g : G) : Areas.Regular (along e X f g) :=
  r.comp (continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const)))

theorem endpoint_total (g : G) (t : ℝ) :
    total (along e X (rate_varies h g).field g) t =
      (endpoint_varies R g).field (g * e.exp (t • X)) := by
  have hd (y : G) := (endpoint_varies R g).derivative (rate_varies h g) y _
    (endpoint_rate h g y)
  have he : (endpoint_varies R g).field g = 0 := by
    apply Lp.ext
    filter_upwards [(endpoint_varies R g).ae g,Lp.coeFn_zero ℝ 2 μ] with ω ho hz
    simp only [ho,hz,endpoint,primitiveTerm,sub_self,map_zero,LinearMap.zero_apply,
      zero_div,add_zero,Pi.zero_apply]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => line_derivative hd g s)
    ((line_cont e X (rate_varies h g).continuous g).intervalIntegrable _ _)
  simpa only [Areas.total,Areas.along,zero_smul,e.zero,mul_one,he,sub_zero] using hi

omit [IsTopologicalGroup G] in
theorem lower_regular (g : G) (i : ι) :
    Areas.Regular (fun t : ℝ => lowerProduct b h g (e.exp (t • X)) i) := by
  have r := (unmarked_varies h (b.e i)).regular.comp
    (e.exp.continuous.comp (continuous_id.smul (continuous_const (y := X)) : Continuous
      fun t : ℝ => t • X))
  exact (Regular.fixed ((R.regular _).all g)).product (r.spatial R.P g)

theorem lower_total (g : G) (t : ℝ) (i : ι) :
    total (fun s : ℝ => lowerProduct b h g (e.exp (s • X)) i) t =
      product (R.row (b.r i) g) (S.T g (K₀ h (b.e i) t)) := by
  have r := regular_line (unmarked_varies h (b.e i)).regular e X 1
  rw [K₀,Areas.based,← r.total_spatial,← (r.spatial R.P g).total_product]
  simp only [Areas.along,one_mul,lowerProduct]

end QINilpotent.PaperI.Loops
