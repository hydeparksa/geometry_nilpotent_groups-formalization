module

public import QINilpotent.PaperII.Leaf.Boundary

/-! The image-plane weighted form has vanishing boundary
integral on almost every translate, at every fixed non-zero scale. -/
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

noncomputable def weightedMinor (f : E → W) (Φ : Submodule ℝ W → ℝ)
    (α : Form W d) (w : Fin d → E) (x : E) :=
  Φ (imageSpan f w x) * minor f α w x

def balanced (μ : Measure E) (v : Fin (d+1) → E) (u : Fin (d+1) → E → ℝ) :=
  ∀ r : ℝ, r ≠ 0 → ∀ᵐ x ∂μ, (∑ j : Side d, ∫ t,
    orientation j * u j.1 (x + r • offset v j t) ∂cube d) = 0

theorem weighted_balance (hf : LipschitzWith k f) (h : Weight d Φ) (α : Form W d)
    (rank : ∀ᵐ x ∂μ, finrank ℝ (plane f x) ≤ d) (v : Fin (d+1) → E) :
    balanced μ v (fun i => weightedMinor f Φ α (i.removeNth v)) := by
  intro r hr
  have t := ae_all_iff.mpr fun j : Side d => slice (μ := μ) (ν := cube d)
    hf.ae_differentiableAt ((continuous_const (y := r)).smul (offset_cont v j)).measurable
  filter_upwards [t,tests_zero hf α rank r v] with x dx z
  let F (j : Side d) := f ∘ sideMap x r v j
  let a (j : Side d) (u : Box d) := Φ (imageSpan f (j.1.removeNth v) (sideMap x r v j u))
  have L (j : Side d) : ∃ l, LipschitzWith l (F j) :=
    ⟨_,hf.comp (side_lip x r v j).choose_spec⟩
  have ma (j : Side d) : Measurable (a j) :=
    (meas_weight h f _).comp (side_lip x r v j).choose_spec.continuous.measurable
  have g (j : Side d) : ∀ᵐ u ∂cube d,
      density f α x r v j u ≠ 0 → Good (F j) (a j) Φ u := by
    filter_upwards [dx j] with u hu
    intro nz
    exact side_good (j := j) hr hu (right_ne_zero_of_mul nz) Φ
  obtain ⟨M,bd⟩ := h.bounded
  have ac : cube d ≪ (volume : Measure (Box d)) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  refine Eq.trans ?_ (transfer ac L (meas_density f α x r v) (int_density hf α x r v)
    ma (M := M) (fun _ _ => bd _) g z)
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun u => ?_)
  exact mul_left_comm _ _ _

end QINilpotent.PaperII.Leaf
