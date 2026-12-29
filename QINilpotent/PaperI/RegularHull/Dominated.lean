module

public import QINilpotent.PaperI.RegularHull.Data

/-! A bounded family converging pointwise also converges in every finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark Scaling Geometry
open scoped Pointwise ENNReal RealInnerProductSpace

variable {Ω M : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup M] {v : Ω → M}

theorem bounded_dominated {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → Ω → M} (hc : ∀ t, HasMoments μ (f t)) (hv : HasMoments μ v)
    (B : ℝ) (hB : ∀ ω, ‖v ω‖ ≤ B)
    (bound : ∃ C : ℝ, ∀ᶠ t in l, ∀ x, ‖f t x‖ ≤ C)
    (lim : ∀ x, Tendsto (fun t => f t x) l (𝓝 (v x))) :
    Approaches μ l f v := by
  let d t x := f t x - v x
  have hd (t) : HasMoments μ (d t) := (hc t).sub hv
  obtain ⟨C,hC⟩ := bound
  refine ⟨hv,MomentLimit.zero_iff.mpr ⟨
    Eventually.of_forall (fun t => hd t),fun p hp ht => ?_⟩⟩
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have pp := ENNReal.toReal_pos hp0 ht
  have hh : Tendsto (fun t => ∫ x, ‖d t x‖ ^ p.toReal ∂μ) l (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C+B)^p.toReal)
      (Eventually.of_forall fun t =>
        (hd t).meas.norm.aemeasurable.pow_const _ |>.aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ fun x => ?_)
    · filter_upwards [hC] with t h
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (h x) (hB x))) pp.le
    · have h := ((lim x).sub (tendsto_const_nhds (x := v x))).norm.rpow_const (Or.inr pp.le)
      simpa only [d,sub_self,norm_zero,Real.zero_rpow pp.ne'] using h
  have h := hh.rpow_const (Or.inr (inv_nonneg.mpr pp.le))
  rw [Real.zero_rpow (inv_ne_zero pp.ne')] at h
  exact h.congr' (Eventually.of_forall fun t =>
    (lpNorm_eq_integral_norm_rpow_toReal hp0 ht (hd t).meas).symm)

end QINilpotent.PaperI.Hull
