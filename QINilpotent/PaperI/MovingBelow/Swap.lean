module

public import QINilpotent.PaperI.MovingAbove.Test
public import QINilpotent.PaperI.EstimateFlux.Straight
public import QINilpotent.PaperI.ScaleMoments.Multiply

/-! An auxiliary bounded random factor allows one compact free test to be removed at a time. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {X L : Type*} [Group X] [MetricSpace X] [LocallyCompactSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart X L}
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsHaarMeasure ν] [SFinite ν]

omit [T2Space Ω] [SecondCountableTopology Ω] [LocallyCompactSpace X] [SFinite ν] in
theorem integral_of_moments {w : ℕ → Ω → ℝ} {a : ℝ} (cw : ∀ i, Continuous (w i))
    (lim : MomentLimit μ atTop w a) :
    Tendsto (fun i => ∫ ω, w i ω ∂μ) atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (lim.dist 1 le_rfl (by simp))
  rw [lpNorm_one_eq_integral_norm (f := fun ω => w i ω - a) ((cw i).sub continuous_const).aestronglyMeasurable]
  have hw : Integrable (w i) μ := (cw i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  simpa only [integral_sub hw (integrable_const a), integral_const,probReal_univ,one_smul]
    using (norm_integral_le_integral_norm (μ := μ) fun ω => w i ω - a)

omit [LocallyCompactSpace X] in
theorem peel (ψ : Kernel e) {w g : Ω → ℝ} {f : X → Ω → ℝ}
    (cw : Continuous w) (cg : Continuous g) (cf : Continuous (Function.uncurry f)) :
    (∫ ω, w ω * (test ν ψ (fun y => f y ω) * g ω) ∂μ) =
      test ν ψ (fun y => ∫ ω, (w ω * f y ω) * g ω ∂μ) := by
  let h (y : X) (ω : Ω) := ψ.val y * ((w ω * f y ω) * g ω)
  have ch : Continuous (Function.uncurry h) := ((test_cont ψ).comp continuous_fst).mul
    (((cw.comp continuous_snd).mul cf).mul (cg.comp continuous_snd))
  have support (x : X) (hx : x ∉ tsupport ψ.val) (ω : Ω) (_ : ω ∈ univ) : h x ω = 0 := by
    simp [h,image_eq_zero_of_notMem_tsupport hx]
  have h₀ := Estimates.compact_parameter_swap (μ := ν) (ν := μ)
    (test_compact ψ) isCompact_univ ch support
  simp only [Measure.restrict_univ,h,integral_const_mul] at h₀
  unfold test
  rw [h₀]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [← integral_mul_const,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

end QINilpotent.PaperI.Moving
