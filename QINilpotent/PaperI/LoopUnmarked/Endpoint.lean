module

public import QINilpotent.PaperI.LoopRows.Theorem

/-! Rebasing an unmarked second increment adds precisely one bilinear endpoint term. -/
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

variable (x : U)

noncomputable def lowerEndpoint (R : Potential S T) (x : U) (g y : G) (ω : Ω) :=
  T.T x (R.f g ω) (R.f y ω - R.f g ω) / 2

noncomputable def lowerVelocity (R : Potential S T) (A : Coefficients Ω U) (x : U)
    (g y : G) (ω : Ω) :=
  T.T x (R.f g ω) (A.v (R.P.shift y ω)) / 2

theorem lowerEndpoint_varies (R : Potential S T) (x : U) (g : G) :
    Varies μ (lowerEndpoint R x g) := by
  have c := R.first.comp (continuous_const (X := G) (y := g))
  exact ((Varies.fixed x).triple c (R.first.sub c) T).div 2

include h

theorem lowerVelocity_varies (g : G) : Varies μ (lowerVelocity R A x g) :=
  ((Varies.fixed x).triple (R.first.comp continuous_const) h.vary T).div 2

theorem lowerEndpoint_rate (g y : G) :
    Rate μ (fun t => lowerEndpoint R x g (y * e.exp (t • X)))
      (lowerEndpoint R x g y) (lowerVelocity R A x g y) := by
  have c : Differentiates μ e X (fun _ => R.f g) (fun _ _ => (0 : U)) := by
    intro l z
    simp only [map_zero]
    exact .fixed ((R.first.map l).all g)
  have f : Differentiates μ e X (fun z ω => R.f z ω - R.f g ω)
      (fun z ω => A.v (R.P.shift z ω)) := by
    intro l z
    simpa only [map_sub,map_zero,sub_zero] using rate_sub (h.df l z) (c l z)
  have d := rate_div (((Differentiates.fixed x).triple c f T).scalar y) 2
  simpa only [lowerEndpoint,lowerVelocity,map_zero,LinearMap.zero_apply,
    zero_add,add_zero] using! d

end QINilpotent.PaperI.Loops
