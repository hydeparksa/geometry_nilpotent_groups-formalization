module

public import QINilpotent.PaperI.LoopUnmarked.Endpoint

/-! The unmarked second increment changes by a product of an incoming and a fresh first value, also when the first marking is nonzero. -/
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

theorem unmarked_difference (g y : G) :
    (unmarked_varies h x).field (g*y) - S.T g ((unmarked_varies h x).field y) =
      (lowerVelocity_varies h x g).field (g*y) := by
  let k := unmarked_varies h x
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (k.field (g*y)) (S.T g (k.field y)),k.ae (g*y),
    shifted_ae R.P (k.ae y) g,(lowerVelocity_varies h x g).ae (g*y),
    R.add g y,velocity_mul h g y,shift_mul R.P (h.lower x).all g y]
    with ω a r s z f v l
  rw [a,Pi.sub_apply,r,s,z]
  simp only [unmarked,lowerVelocity,l,v,f,map_add,map_smul,LinearMap.add_apply,smul_eq_mul]
  ring

theorem unmarked_increment [IsTopologicalGroup G] (g : G) (t : ℝ) :
    changeBase e S X (unmarked_varies h x).field g t =
      (lowerEndpoint_varies R x g).field (g * e.exp (t • X)) := by
  let p := lowerEndpoint_varies R x g
  let v := lowerVelocity_varies h x g
  let k := unmarked_varies h x
  have hd (y : G) := p.derivative v y _ (lowerEndpoint_rate h x g y)
  have he : p.field g = 0 := by
    apply Lp.ext
    filter_upwards [p.ae g,Lp.coeFn_zero ℝ 2 μ] with ω ho hz
    simp only [ho,hz,lowerEndpoint,sub_self,map_zero,zero_div,Pi.zero_apply]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => line_derivative hd g s)
    ((line_cont e X v.continuous g).intervalIntegrable _ _)
  have eq (s : ℝ) : Areas.along e X k.field g s - S.T g (Areas.along e X k.field 1 s) =
      Areas.along e X v.field g s := by
    simp only [Areas.along,one_mul]
    exact unmarked_difference h x g _
  have r₁ := regular_line k.regular e X 1
  have r₂ := regular_line k.regular e X g
  change changeBase e S X k.field g t = p.field _
  rw [changeBase,Areas.based,← r₁.total_spatial]
  unfold Areas.total
  rw [← intervalIntegral.integral_sub (r₂.continuous.intervalIntegrable _ _)
    ((r₁.spatial R.P g).continuous.intervalIntegrable _ _),funext eq,hi]
  rw [Areas.along,Areas.along,zero_smul,e.zero,mul_one,he,sub_zero]

end QINilpotent.PaperI.Loops
