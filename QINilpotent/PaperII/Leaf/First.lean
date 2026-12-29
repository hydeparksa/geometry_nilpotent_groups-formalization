module

public import QINilpotent.PaperII.Leaf.Weak

/-! Paper II, Lemma mult:leaf, first assertion. The weighted
pullback vanishes at smaller rank and is weakly closed. -/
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

noncomputable def weighted (f : E → W) (Φ : Submodule ℝ W → ℝ)
    (α : Form W d) (x : E) :=
  Φ (plane f x) • pull f (fun _ => α) x

omit [FiniteDimensional ℝ E] in
theorem weight_bound (hf : LipschitzWith k f) (h : Weight d Φ)
    (α : Form W d) (w : Fin d → E) : Bounded (weightedMinor f Φ α w) := by
  obtain ⟨M,b⟩ := h.bounded
  refine ⟨(meas_weight h f w).mul (meas_minor f α w),
    M * (‖α‖ * ∏ j, (k:ℝ) * ‖w j‖),fun x => ?_⟩
  rw [weightedMinor,norm_mul]
  exact mul_le_mul (b _) (minor_bound hf α w x) (norm_nonneg _)
    ((norm_nonneg _).trans (b ⊥))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace W] [BorelSpace W] in
theorem weighted_eq (Φ : Submodule ℝ W → ℝ) (α : Form W d) (w : Fin d → E)
    (h : finrank ℝ (plane f x) ≤ d) :
    weighted f Φ α x w = weightedMinor f Φ α w x := by
  change Φ (plane f x) * minor f α w x = Φ (imageSpan f w x) * minor f α w x
  by_cases z : minor f α w x = 0
  · rw [z,mul_zero,mul_zero]
  rw [image_eq z h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace W] [BorelSpace W] in
theorem weighted_zero (Φ : Submodule ℝ W → ℝ) (α : Form W d)
    (h : finrank ℝ (plane f x) < d) : weighted f Φ α x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro w
  exact mul_eq_zero_of_right _ (rank_zero h (fun _ => α) w)

theorem mult_leaf_one (hf : LipschitzWith k f)
    (rank : ∀ᵐ x ∂μ, finrank ℝ (plane f x) ≤ d)
    (h : Weight d Φ) (α : Form W d) : weakClosed μ (weighted f Φ α) := by
  intro χ hc hs v
  refine Eq.trans (weak_pairing (fun i => weight_bound hf h α (i.removeNth v)) ?_ hc hs)
    (balanced_weak (fun i => weight_bound hf h α (i.removeNth v))
      (weighted_balance hf h α rank v) hc hs)
  filter_upwards [rank] with x hx using fun i => weighted_eq Φ α _ hx

end QINilpotent.PaperII.Leaf
