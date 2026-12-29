module

public import QINilpotent.PaperII.Leaf.Difference

/-! The weak exterior derivative is tested on compactly
supported smooth scalar functions and constant frames. -/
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

def weakClosed (μ : Measure E) (U : E → Form E d) : Prop :=
  ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v : Fin (d+1) → E,
    (∫ x, wedge (fderiv ℝ χ x) (U x) v ∂μ) = 0

omit [FiniteDimensional ℝ E] in
theorem test_integrable (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (y : E) :
    Integrable (fun x => fderiv ℝ χ x y) μ :=
  (ContinuousLinearMap.apply ℝ ℝ y).integrable_comp
    ((hc.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hs.fderiv ℝ))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [IsAddHaarMeasure μ] in
theorem Bounded.mul_int (h : Bounded a) {f : E → ℝ} (t : Integrable f μ) :
    Integrable (fun x => a x * f x) μ := by
  obtain ⟨K,b⟩ := h.bound
  exact t.bdd_mul h.meas.aestronglyMeasurable (Eventually.of_forall b)

omit [FiniteDimensional ℝ E] in
theorem weak_pairing (hu : ∀ i, Bounded (u i)) {U : E → Form E d}
    (h : ∀ᵐ x ∂μ, ∀ i : Fin (d+1), U x (i.removeNth v) = u i x)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    (∫ x, wedge (fderiv ℝ χ x) (U x) v ∂μ) =
      ∑ i, sign i * ∫ x, u i x * fderiv ℝ χ x (v i) ∂μ := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    ((hu i).mul_int (test_integrable hc hs (v i))).const_mul (sign i))]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [wedge_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hx i]
  simp [sign,zsmul_eq_mul,mul_comm]

end QINilpotent.PaperII.Leaf
