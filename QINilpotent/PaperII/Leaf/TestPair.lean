module

public import QINilpotent.PaperII.Leaf.Scale

/-! Smoothing a bounded coefficient by a test function.
The reflected coefficient gives the derivative of the original test
with a positive sign at the origin. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {r : ℝ} {x : E}
    {v : Fin (d+1) → E} {i : Fin (d+1)} {j : Fin (d+1) × Bool}
open Forms
variable {m : ℕ} {a χ : E → ℝ} {M : ℝ} {u : Fin (d+1) → E → ℝ}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ]
open ContinuousLinearMap
open scoped Convolution

structure Bounded (a : E → ℝ) : Prop where
  meas : Measurable a
  bound : ∃ K : ℝ, ∀ x, ‖a x‖ ≤ K

noncomputable def pair (μ : Measure E) (χ a : E → ℝ) (z : E) :=
  ∫ x, a (x-z) * χ x ∂μ

theorem Bounded.reflect (h : Bounded a) :
    LocallyIntegrable (fun x => a (-x)) μ := by
  obtain ⟨K,b⟩ := h.bound
  apply (continuous_const (y := K)).locallyIntegrable.mono
    (h.meas.comp measurable_neg).aestronglyMeasurable
  filter_upwards with x
  exact (b _).trans (Real.le_norm_self _)

theorem pair_convolution (μ : Measure E) [IsAddHaarMeasure μ] (χ a : E → ℝ) :
    pair μ χ a = ((fun x => a (-x)) ⋆[mul ℝ ℝ, μ] χ) := by
  funext z
  rw [MeasureTheory.convolution_def,← integral_neg_eq_self]
  simp only [neg_neg,sub_neg_eq_add,ContinuousLinearMap.mul_apply']
  rw [pair,← integral_add_left_eq_self _ z]
  simp [add_sub_cancel_left]

theorem pair_smooth (h : Bounded a) (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    ContDiff ℝ ∞ (pair μ χ a) := by
  rw [pair_convolution]
  exact hs.contDiff_convolution_right _ h.reflect hc

theorem pair_diff (h : Bounded a) (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (v : E) :
    fderiv ℝ (pair μ χ a) 0 v = ∫ x, a x * fderiv ℝ χ x v ∂μ := by
  have t := hs.hasFDerivAt_convolution_right (mul ℝ ℝ) (h.reflect (μ := μ))
    (hc.of_le (by simp)) 0
  have int := (hs.fderiv ℝ).convolutionExists_right ((mul ℝ ℝ).precompR E)
    (h.reflect (μ := μ)) (hc.continuous_fderiv (by simp)) 0
  rw [pair_convolution,t.fderiv,MeasureTheory.convolution_def,
    ContinuousLinearMap.integral_apply int,← integral_neg_eq_self]
  simp only [zero_sub,neg_neg]
  rfl

end QINilpotent.PaperII.Leaf
