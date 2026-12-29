module

public import QINilpotent.PaperII.Leaf.Side

/-! The Borel structure on planes is tested on spanning
frames. Values on lower-dimensional spans are immaterial since
the corresponding minors vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {r : ℝ} {x : E}
    {v : Fin (d+1) → E} {i : Fin (d+1)} {j : Fin (d+1) × Bool}
open Forms
variable [FiniteDimensional ℝ W] {θ : W → Form W d} {f : E → W} {k : ℝ≥0}
variable {α : Form W d} {Φ : Submodule ℝ W → ℝ} {w : Fin d → E}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace W] [BorelSpace W] {μ : Measure E} [IsAddHaarMeasure μ]

structure Weight (d : ℕ) (Φ : Submodule ℝ W → ℝ) : Prop where
  bounded : ∃ M : ℝ, ∀ U, ‖Φ U‖ ≤ M
  borel : Measurable (fun u : Fin d → W => Φ (Submodule.span ℝ (range u)))

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem minor_bound (hf : LipschitzWith k f) (α : Form W d) (w : Fin d → E) (x : E) :
    ‖minor f α w x‖ ≤ ‖α‖ * ∏ j, (k:ℝ) * ‖w j‖ := by
  refine (α.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) ?_) (norm_nonneg _))
  intro j _
  exact ((fderiv ℝ f x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem meas_frame (f : E → W) (w : Fin d → E) :
    Measurable (fun x => fderiv ℝ f x ∘ w) := by
  apply Measurable.of_eval
  intro j
  exact ((ContinuousLinearMap.apply ℝ W (w j)).continuous.measurable).comp
    (measurable_fderiv ℝ f)

omit [FiniteDimensional ℝ E] in
theorem meas_weight (h : Weight d Φ) (f : E → W) (w : Fin d → E) :
    Measurable (fun x => Φ (imageSpan f w x)) := h.borel.comp (meas_frame f w)

omit [FiniteDimensional ℝ E] in
theorem meas_minor (f : E → W) (α : Form W d) (w : Fin d → E) :
    Measurable (minor f α w) := α.toContinuousMultilinearMap.cont.measurable.comp (meas_frame f w)

end QINilpotent.PaperII.Leaf
