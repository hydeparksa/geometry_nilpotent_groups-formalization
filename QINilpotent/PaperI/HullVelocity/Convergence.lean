module

public import QINilpotent.PaperI.WordRates.Gauge
public import QINilpotent.PaperI.GaugeVelocity.Fields

/-! Uniformly bounded difference quotients on the compact hull converge in every finite moment by dominated convergence. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {Ω M : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup M] {v : Ω → M}

theorem compact_moments (hc : Continuous v) : PolyMoments μ v := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact PolyMoments.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun x => h x (mem_univ _))

theorem compact_dominated {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → Ω → M} (hc : ∀ t, Continuous (f t)) (hv : Continuous v)
    (bound : ∃ C : ℝ, ∀ᶠ t in l, ∀ x, ‖f t x‖ ≤ C)
    (lim : ∀ x, Tendsto (fun t => f t x) l (𝓝 (v x))) :
    Approaches μ l f v := by
  let d t x := f t x - v x
  have hd (t) : Continuous (d t) := (hc t).sub hv
  obtain ⟨C,hC⟩ := bound
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨(compact_moments μ hv).all,MomentLimit.zero_iff.mpr ⟨
    Eventually.of_forall (fun t => (compact_moments μ (hd t)).all),fun p hp ht => ?_⟩⟩
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have pp := ENNReal.toReal_pos hp0 ht
  have hh : Tendsto (fun t => ∫ x, ‖d t x‖ ^ p.toReal ∂μ) l (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C+B)^p.toReal)
      (Eventually.of_forall fun t =>
        ((hd t).norm.rpow_const (fun _ => Or.inr pp.le)).aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ fun x => ?_)
    · filter_upwards [hC] with t h
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (h x) (hB x (mem_univ _)))) pp.le
    · have h := ((lim x).sub (tendsto_const_nhds (x := v x))).norm.rpow_const (Or.inr pp.le)
      simpa only [d,sub_self,norm_zero,Real.zero_rpow pp.ne'] using h
  have h := hh.rpow_const (Or.inr (inv_nonneg.mpr pp.le))
  rw [Real.zero_rpow (inv_ne_zero pp.ne')] at h
  exact h.congr' (Eventually.of_forall fun t =>
    (lpNorm_eq_integral_norm_rpow_toReal hp0 ht (hd t).aestronglyMeasurable).symm)

end QINilpotent.PaperI.Hull
