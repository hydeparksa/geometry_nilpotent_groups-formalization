module

public import QINilpotent.PaperI.GradedComparison.Samples

/-! Convergence of a random field on the sample filter is exactly convergence in probability to its deterministic limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable [IsProbabilityMeasure μ] {M : Type*} [NormedAddCommGroup M]
    {f : ℕ → Ω → M} {x : M}

omit [IsProbabilityMeasure μ] in
theorem samples_iff : Tendsto (fun z : ℕ × Ω => f z.1 z.2) (samples μ) (𝓝 x) ↔
    TendstoInMeasure μ f atTop (fun _ => x) := by
  rw [Metric.tendsto_nhds,tendstoInMeasure_iff_norm]
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro _
  change Tendsto (fun n => μ {ω | ¬ dist (f n ω) x < ε}) atTop (𝓝 0) ↔ _
  simp only [dist_eq_norm,not_lt]

theorem MomentLimit.samples (h : MomentLimit μ atTop f x) :
    Tendsto (fun z : ℕ × Ω => f z.1 z.2) (Scaling.samples μ) (𝓝 x) := by
  apply samples_iff.mpr
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have t := ENNReal.tendsto_ofReal (h.dist 1 le_rfl (by simp))
  rw [ENNReal.ofReal_zero] at t
  apply t.congr'
  filter_upwards [h.mem] with n hn
  exact ofReal_lpNorm ((hn.sub (.const x)) 1 (by simp))

end QINilpotent.PaperI.Scaling
