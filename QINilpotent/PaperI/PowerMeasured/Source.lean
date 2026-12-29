module

public import QINilpotent.PaperI.PowerWeights.Closure
public import QINilpotent.PaperI.AreaHigh.Algebra

/-! The unscaled first pairings are a linear map on the dual of the first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U Z ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {x : ι → U}
    {t : Triple U Z} {u : Dual ℝ U → G → Hilbert μ}

namespace Potential

variable (R : Potential S T)

theorem row_sum (l m : Dual ℝ U) (g : G) : R.row (l+m) g = R.row l g + R.row m g := by
  apply Lp.ext
  filter_upwards [R.row_ae (l+m) g,R.row_ae l g,R.row_ae m g,
    Lp.coeFn_add (R.row l g) (R.row m g)] with ω a b c d
  rw [a,d,Pi.add_apply,b,c,LinearMap.add_apply]

theorem row_scale (l : Dual ℝ U) (r : ℝ) (g : G) : R.row (r • l) g = r • R.row l g := by
  apply Lp.ext
  filter_upwards [R.row_ae (r • l) g,R.row_ae l g,Lp.coeFn_smul r (R.row l g)] with ω a b c
  rw [a,c,Pi.smul_apply,b,LinearMap.smul_apply]

variable (e) [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    (σ : DyadicLaw G)

noncomputable def source : Dual ℝ U →ₗ[ℝ] Estimates.Family e μ where
  toFun l := paired ν (sample σ (R.row l)) (sample_cont σ (R.regular l).continuous)
  map_add' l m := by
    refine Eq.trans ?_ (paired_add (sample_cont σ (R.regular l).continuous)
      (sample_cont σ (R.regular m).continuous))
    exact paired_congr fun _ _ => R.row_sum _ _ _
  map_smul' r l := by
    refine Eq.trans ?_ (paired_smul (sample_cont σ (R.regular l).continuous) (fun _ => r))
    exact paired_congr fun _ _ => R.row_scale _ _ _

noncomputable def central : Estimates.Family e μ :=
  paired ν (sample σ R.third.field) (sample_cont σ R.third.continuous)

theorem at_source (l : Dual ℝ U) (s : ℝ) : atHeight s (R.source e ν σ l) =
    observe ν σ e s (R.first.map l) := rfl

theorem at_central (s : ℝ) : atHeight s (R.central e ν σ) =
    observe ν σ e s R.third := rfl

end Potential

end QINilpotent.PaperI.Powers
