module

public import QINilpotent.PaperII.Leaf.Weight

/-! The signed density of one face and its smooth image tests. -/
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

noncomputable def density (f : E → W) (α : Form W d) (x : E) (r : ℝ)
    (v : Fin (d+1) → E) (j : Side d) (t : Box d) :=
  orientation j * minor f α (j.1.removeNth v) (sideMap x r v j t)

omit [FiniteDimensional ℝ E] in
theorem meas_density (f : E → W) (α : Form W d) (x : E) (r : ℝ)
    (v : Fin (d+1) → E) (j : Side d) : Measurable (density f α x r v j) :=
  measurable_const.mul ((meas_minor f α _).comp
    (side_lip x r v j).choose_spec.continuous.measurable)

omit [FiniteDimensional ℝ E] in
theorem int_density (hf : LipschitzWith k f) (α : Form W d) (x : E) (r : ℝ)
    (v : Fin (d+1) → E) (j : Side d) : Integrable (density f α x r v j) (cube d) := by
  refine Integrable.of_bound (meas_density ..).aestronglyMeasurable
    (‖α‖ * ∏ i, (k:ℝ) * ‖j.1.removeNth v i‖) ?_
  filter_upwards with t
  rw [density,norm_mul,orientation_norm,one_mul]
  exact minor_bound hf _ _ _

omit [MeasurableSpace W] [BorelSpace W] in
theorem tests_zero (hf : LipschitzWith k f) (α : Form W d)
    (rank : ∀ᵐ x ∂μ, finrank ℝ (plane f x) ≤ d) (r : ℝ) (v : Fin (d+1) → E) :
    ∀ᵐ x ∂μ, ∀ n, (∑ j : Side d, ∫ t, test n (f (sideMap x r v j t)) *
      density f α x r v j t ∂cube d) = 0 := by
  apply ae_all_iff.mpr
  intro n
  have sm : ContDiff ℝ ∞ (fun w : W => test n w • α) := (test_smooth n).smul contDiff_const
  filter_upwards [boundary_zero hf sm rank r v] with x hx
  refine Eq.trans ?_ hx
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards with t
  change test n _ * (orientation j * minor _ _ _ _) =
    orientation j * (test n (f (sideMap x r v j t)) * minor f α (j.1.removeNth v)
      (sideMap x r v j t))
  ring

end QINilpotent.PaperII.Leaf
