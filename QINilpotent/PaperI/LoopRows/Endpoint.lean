module

public import QINilpotent.PaperI.LoopRows.Fields

/-! The endpoint polynomial in the change-of-base formula and its first derivative in all finite moments. -/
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

section
variable (R : Potential S T)

noncomputable def endpoint (g y : G) (ω : Ω) :=
  primitiveTerm T (R.f g ω) (R.f y ω - R.f g ω)

noncomputable def endpointRate (A : Coefficients Ω U) (g y : G) (ω : Ω) :=
  primitiveVelocity T (R.f g ω) (R.f y ω - R.f g ω) (A.v (R.P.shift y ω))

theorem endpoint_varies (g : G) : Varies μ (endpoint R g) := by
  have c := R.first.comp (continuous_const (X := G) (y := g))
  have b := R.first.sub c
  exact ((c.triple c b T).div 3).add ((b.triple c b T).div 6)

end

include h

theorem rate_varies (g : G) : Varies μ (endpointRate R A g) := by
  have c := R.first.comp (continuous_const (X := G) (y := g))
  have b := R.first.sub c
  exact ((c.triple c h.vary T).div 3).add
    (((h.vary.triple c b T).add (b.triple c h.vary T)).div 6)

theorem endpoint_rate (g y : G) :
    Rate μ (fun t => endpoint R g (y * e.exp (t • X))) (endpoint R g y) (endpointRate R A g y) := by
  have c : Differentiates μ e X (fun _ => R.f g) (fun _ _ => (0 : U)) := by
    intro l z
    simp only [map_zero]
    exact .fixed ((R.first.map l).all g)
  have b : Differentiates μ e X (fun z ω => R.f z ω - R.f g ω)
      (fun z ω => A.v (R.P.shift z ω)) := by
    intro l z
    simpa only [map_sub,map_zero,sub_zero] using rate_sub (h.df l z) (c l z)
  have d := rate_add (rate_div ((c.triple c b T).scalar y) 3)
    (rate_div ((b.triple c b T).scalar y) 6)
  simpa only [endpoint,endpointRate,primitiveTerm,primitiveVelocity,map_zero,
    LinearMap.zero_apply,zero_add,add_zero] using! d

end QINilpotent.PaperI.Loops
