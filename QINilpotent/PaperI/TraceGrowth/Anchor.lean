module

public import QINilpotent.PaperI.TraceGrowth.Third

/-! A derivative of a distribution is unchanged when we subtract a constant from its potential. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] {K : Set G}
    {f h : G → Hilbert μ}

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [SFinite ν] [ν.IsMulRightInvariant] (σ : DyadicLaw G)
    (law : smoothLaw e)

omit [IsProbabilityMeasure μ] in
theorem anchored_derivative (hf : Continuous f) (Z : L) (d : ℝ) :
    Estimates.D law Z (atHeight d (paired ν (sample σ (anchored f))
      (sample_cont σ (anchored_cont hf)))) =
    Estimates.D law Z (atHeight d (paired ν (sample σ f) (sample_cont σ hf))) := by
  let c : ℕ → G → Hilbert μ := fun _ _ => f 1
  have hc : ∀ n, Continuous (c n) := fun _ => continuous_const
  have he : Estimates.D law Z (atHeight d (paired ν c hc)) = 0 := by
    funext n
    apply LinearMap.ext
    intro φ
    have hh := Areas.by_parts law ν (hc n) (continuous_const (y := (0 : Hilbert μ))) Z
      (fun _ => hasDerivAt_const _ _) φ
    rw [D_apply,atHeight_apply,← smul_neg,paired,← hh,pair_apply]
    simp
  change Estimates.D law Z (atHeight d (paired ν (fun n g => sample σ f n g - c n g)
    (fun n => (sample_cont σ hf n).sub (hc n)))) = _
  rw [paired_sub (sample_cont σ hf) hc,atHeight_sub,map_sub,he,sub_zero]

end QINilpotent.PaperI.Traces
