module

public import QINilpotent.PaperII.Leaf.Tangent
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The derivative of the convolution of a Lipschitz map with
a smooth bump is the convolution of its almost everywhere derivative. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f g : E → W} {k l : ℝ≥0}
    {x : E} {φ : ContDiffBump (0 : E)}
open ContinuousLinearMap
open scoped Convolution

noncomputable def avg (μ : Measure E) [IsAddHaarMeasure μ]
    (φ : ContDiffBump (0 : E)) (f : E → W) :=
  φ.normed μ ⋆[lsmul ℝ ℝ, μ] f

theorem avg_smooth (hf : Continuous f) : ContDiff ℝ ∞ (avg μ φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable

theorem avg_diff (hf : LipschitzWith k f) (x : E) :
    fderiv ℝ (avg μ φ f) x = avg μ φ (fderiv ℝ f) x := by
  let p := φ.normed μ
  have cp : Continuous p := φ.continuous_normed
  have hs : HasCompactSupport p := φ.hasCompactSupport_normed
  let u (x t : E) := p t • f (x - t)
  let v (t : E) := p t • fderiv ℝ f (x - t)
  have hc (z) : Continuous (u z) :=
    cp.smul (hf.continuous.comp (continuous_const.sub continuous_id))
  have hi : Integrable (u x) μ :=
    (hc x).integrable_of_hasCompactSupport (hs.smul_right (f' := fun t => f (x - t)))
  have mv : AEStronglyMeasurable v μ :=
    (cp.measurable.smul ((measurable_fderiv ℝ f).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have b : Integrable (fun t => p t * ↑k) μ :=
    (cp.integrable_of_hasCompactSupport hs).mul_const _
  have j := hasFDerivAt_integral_of_dominated_loc_of_lip (x₀ := x) (F := u) univ_mem
    (Eventually.of_forall fun z => (hc z).aestronglyMeasurable) hi mv
    (bound := fun t => p t * ↑k) ?_ b ?_
  · exact j.2.fderiv
  · filter_upwards with t
    apply LipschitzOnWith.of_dist_le_mul
    intro y _ z _
    change dist (p t • f (y - t)) (p t • f (z - t)) ≤ |p t * ↑k| * dist y z
    rw [dist_smul₀,Real.norm_eq_abs,abs_mul,abs_of_nonneg k.coe_nonneg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using hf.dist_le_mul (y-t) (z-t)) (abs_nonneg _)
  filter_upwards [(Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae
    hf.ae_differentiableAt] with t dt
  exact (dt.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)).const_smul (p t)

end QINilpotent.PaperII.Leaf
