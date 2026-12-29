module

public import QINilpotent.PaperII.Admissible.Borel

/-! Integration against bounded Borel multipliers. The conclusion
includes the indicator of every Borel level set. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure A} {r : A → ℝ} {u : A → E} {s : Set E}

theorem Annihilates.simple (h : Annihilates μ u r) (m : Measurable u) (a : Integrable r μ)
    (q : SimpleFunc E ℝ) :
    Integrable (fun x => q (u x) * r x) μ ∧ (∫ x, q (u x) * r x ∂μ) = 0 := by
  induction q using SimpleFunc.induction with
  | @const c s hs =>
    have t : (fun x => SimpleFunc.piecewise s hs (SimpleFunc.const E c)
        (SimpleFunc.const E 0) (u x) * r x) = fun x => c * (u ⁻¹' s).indicator r x := by
      funext x
      by_cases e : u x ∈ s <;> simp [SimpleFunc.coe_piecewise,e]
    rw [t,integral_const_mul,integral_indicator (hs.preimage m),h.set m a hs,mul_zero]
    exact ⟨(a.indicator (hs.preimage m)).const_mul c,rfl⟩
  | @add f g _ jf jg =>
    simp only [FunLike.coe_add,Pi.add_apply,add_mul,integral_add jf.1 jg.1,jf.2,jg.2,add_zero]
    exact ⟨jf.1.add jg.1,trivial⟩

theorem Annihilates.bounded (h : Annihilates μ u r) (m : Measurable u) (a : Integrable r μ)
    {q : E → ℝ} (hq : Measurable q) {C : ℝ} (b : ∀ y, ‖q y‖ ≤ C) :
    (∫ x, q (u x) * r x ∂μ) = 0 := by
  let S := {y : ℝ | ‖y‖ ≤ C}
  have z : (0 : ℝ) ∈ S := by simpa [S] using (norm_nonneg _).trans (b 0)
  let p := SimpleFunc.approxOn q hq S 0 z
  have t : Tendsto (fun n => ∫ x, p n (u x) * r x ∂μ) atTop
      (𝓝 (∫ x, q (u x) * r x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖r x‖)
      (fun n => (h.simple m a (p n)).1.aestronglyMeasurable) (a.norm.const_mul _) ?_ ?_
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (show ‖p n (u x)‖ ≤ C from SimpleFunc.approxOn_mem hq z n (u x)) (norm_nonneg _)
    filter_upwards with x
    exact (SimpleFunc.tendsto_approxOn hq z (subset_closure (b (u x)))).mul_const (r x)
  simp_rw [fun n => (h.simple m a (p n)).2] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

end QINilpotent.PaperII.Admissible
