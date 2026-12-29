module

public import QINilpotent.PaperII.Rows.Local

/-! Distributional divergence of a bounded field on the
Euclidean source. Local Lipschitz factors have locally bounded
derivatives and can be paired with the field. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}

structure Field (Y : E → E) : Prop where
  meas : Measurable Y
  bound : ∃ K : ℝ, ∀ x, ‖Y x‖ ≤ K

def DivFree (μ : Measure E) (a : E → ℝ) (Y : E → E) :=
  ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∫ x, a x * fderiv ℝ χ x (Y x) ∂μ) = 0

theorem Field.meas_diff (h : Field Y) (a : E → ℝ) :
    Measurable (fun x => fderiv ℝ a x (Y x)) := by
  have c : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact c.measurable.comp ((measurable_fderiv ℝ a).prodMk h.meas)

theorem Field.local_diff (h : Field Y) (ha : LocallyLipschitz a) :
    LocallyIntegrable (fun x => fderiv ℝ a x (Y x)) μ := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  obtain ⟨B,hB⟩ := h.bound
  obtain ⟨C,hC⟩ := local_bound ha hk
  refine IntegrableOn.of_bound hk.measure_lt_top (h.meas_diff a).aestronglyMeasurable
    (C * B) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact ((fderiv ℝ a x).le_opNorm _).trans
    (mul_le_mul (hC x hx) (hB x) (norm_nonneg _) C.coe_nonneg)

theorem Field.int_diff (h : Field Y) (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Integrable (fun x => fderiv ℝ χ x (Y x)) μ := by
  obtain ⟨B,hB⟩ := h.bound
  have d := (hc.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (hs.fderiv ℝ) (μ := μ)
  refine (d.norm.mul_const B).mono' (h.meas_diff χ).aestronglyMeasurable ?_
  filter_upwards with x
  exact ((fderiv ℝ χ x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))

end QINilpotent.PaperII.Leaf
