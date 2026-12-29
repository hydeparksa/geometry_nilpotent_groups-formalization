module

public import QINilpotent.PaperI.HullVelocity.Convergence
public import QINilpotent.PaperI.ExampleJets.Velocity

/-! The bounded difference quotient criterion on a probability space, without a compactness assumption on the sample space. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {E : Type} [NormedAddCommGroup E] {v : Ω → E}

theorem dominated {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → Ω → E} (hc : ∀ t, AEStronglyMeasurable (f t) μ)
    (hv : AEStronglyMeasurable v μ)
    (bound : ∃ C : ℝ, ∀ᶠ t in l, ∀ x, ‖f t x‖ ≤ C)
    (bounded : ∃ B : ℝ, ∀ x, ‖v x‖ ≤ B)
    (lim : ∀ x, Tendsto (fun t => f t x) l (𝓝 (v x))) :
    Approaches μ l f v := by
  let d t x := f t x - v x
  have hd (t) : AEStronglyMeasurable (d t) μ := (hc t).sub hv
  obtain ⟨C,hC⟩ := bound
  obtain ⟨B,hB⟩ := bounded
  have u := PolyMoments.of_bound hv B (ae_of_all _ hB)
  have w (t) (h : ∀ x, ‖f t x‖ ≤ C) : HasMoments μ (d t) :=
    (PolyMoments.of_bound (hd t) (C+B) (ae_of_all _ fun x =>
      (norm_sub_le _ _).trans (add_le_add (h x) (hB x)))).all
  refine ⟨u.all,MomentLimit.zero_iff.mpr ⟨hC.mono w,fun p hp ht => ?_⟩⟩
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have pp := ENNReal.toReal_pos hp0 ht
  have hh : Tendsto (fun t => ∫ x, ‖d t x‖ ^ p.toReal ∂μ) l (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C+B)^p.toReal)
      (Eventually.of_forall fun t => ((continuous_id.rpow_const (fun _ => Or.inr pp.le)).comp_aestronglyMeasurable
        (hd t).norm)) ?_ (integrable_const _)
      (ae_of_all _ fun x => ?_)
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
    (lpNorm_eq_integral_norm_rpow_toReal hp0 ht (hd t)).symm)


end QINilpotent.PaperI.Examples.Heis
