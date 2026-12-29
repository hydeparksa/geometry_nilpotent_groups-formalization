module

public import QINilpotent.PaperI.VelocityLimits.Upgrade

/-! A criterion for moment differentiability in terms of Hilbert-space derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → Ω → ℝ} {a v : Ω → ℝ} {x : ℝ → Hilbert μ} {z : Hilbert μ} {s : ℝ}

variable [IsProbabilityMeasure μ]

theorem Rate.of_strong (dx : HasDerivAt x z 0)
    (hx : ∀ t, ⇑(x t) =ᵐ[μ] f t) (ha : ⇑(x 0) =ᵐ[μ] a) (hz : ⇑z =ᵐ[μ] v)
    (ma : All (x 0)) (mz : All z)
    (bound : ∀ (t : ℝ), t ≠ 0 → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      MemLp (⇑(t⁻¹ • (x t - x 0))) p μ ∧ size p (t⁻¹ • (x t - x 0)) ≤ size p z) :
    Rate μ f a v := by
  have he (t : ℝ) : ⇑(t⁻¹ • (x t - x 0)) =ᵐ[μ] fun ω => t⁻¹ • (f t ω - a ω) := by
    filter_upwards [Lp.coeFn_smul t⁻¹ (x t - x 0),Lp.coeFn_sub (x t) (x 0),
      hx t,ha] with ω e g h k
    rw [e,Pi.smul_apply,g,Pi.sub_apply,h,k]
  refine ⟨(hx 0).symm.trans ha,HasMoments.congr ma ha,
    Approaches.of_two (HasMoments.congr mz hz) ?_ ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht p hp
    apply (memLp_congr_ae (he t)).mp
    rcases le_total 1 p with r|r
    · exact (bound _ ht p r hp).1
    · exact (Lp.memLp _).mono_exponent (r.trans (by norm_num))
  · rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero] at dx
    simp only [zero_add] at dx
    exact dx.congr' (Eventually.of_forall fun t => difference_norm (hx t) ha hz)
  · intro p hp ht
    refine ⟨size p z,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t h
    rw [← lp_ae p (he t)]
    exact (bound _ h p hp ht).2

end QINilpotent.PaperI.Scaling
