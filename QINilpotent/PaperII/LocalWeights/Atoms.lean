module

public import QINilpotent.PaperII.LocalWeights.Window

/-! Localise the density to inverse images of shrinking balls in
the label space. At a null fibre these integrals tend to zero. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalWeights
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {h : E → W} {k : ℝ≥0} {x : E} {y : W} {r R : ℝ} {a b χ : E → ℝ} {φ ψ : W → ℝ}
variable {η : ContDiffBump x} {C : ℝ}
variable {X : Type*} [MetricSpace X] {g : E → X} {K : Set X}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem restrict {s : Set E} (b : Bounded a) (m : MeasurableSet s) :
    Bounded (s.indicator a) := by
  obtain ⟨M,t⟩ := b.bound
  exact ⟨b.meas.indicator m,M,fun x => (norm_indicator_le_norm_self a x).trans (t x)⟩

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem vanish (b : Bounded a) (l : Continuous h) (s : Continuous ψ) (η : ContDiffBump x)
    (m : ∀ K, IsCompact K → MeasurableSet (g ⁻¹' K))
    (t : μ (g ⁻¹' {g x}) = 0) {P : ℕ → Set X} (c : ∀ n, IsCompact (P n))
    (r : ∀ y, y ≠ g x → ∀ᶠ n in atTop, y ∉ P n) :
    Tendsto (fun n => sample μ η h ((g ⁻¹' P n).indicator a) ψ) atTop (𝓝 0) := by
  rw [← integral_zero E ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖a z * localise η h ψ z‖)
    (fun n => ((restrict b (m _ (c n))).mul_int
      (localise_int η l s)).aestronglyMeasurable) (b.mul_int (localise_int η l s)).norm ?_ ?_
  · intro n
    filter_upwards with z
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_indicator_le_norm_self a z) (norm_nonneg _)
  have e : ∀ᵐ z ∂μ, g z ≠ g x := ae_iff.mpr (by simp only [ne_eq,not_not]; exact t)
  filter_upwards [e] with z u
  apply tendsto_const_nhds.congr'
  filter_upwards [r _ u] with n q
  rw [indicator_of_notMem (show z ∉ g ⁻¹' P n from q),zero_mul]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] [FiniteDimensional ℝ E] [BorelSpace E]
    [IsAddHaarMeasure μ] in
theorem countable [SFinite μ] (m : ∀ K, IsCompact K → MeasurableSet (g ⁻¹' K)) :
    Set.Countable {y | 0 < μ (g ⁻¹' {y})} := by
  apply Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => m _ isCompact_singleton)
  intro x y n
  exact (Set.disjoint_singleton.mpr n).preimage g

end QINilpotent.PaperII.LocalWeights
