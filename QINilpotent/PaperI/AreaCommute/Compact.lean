module

public import QINilpotent.PaperI.AreaWindow.Fourth
public import QINilpotent.PaperI.AreaWeak.ByParts

/-! Differentiating a compactly supported family of Hilbert-valued integrals. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Y Z : L}
    {f u v x y z u' v' : G → Hilbert μ} {φ : Kernel e}

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]

omit [Group G] [IsTopologicalGroup G] in
theorem compact_derivative [SecondCountableTopology G] {K : Set G} (hK : IsCompact K)
    {F H : ℝ → G → Hilbert μ} (hf : ∀ t, Continuous (F t))
    (hh : Continuous (Function.uncurry H))
    (hf₀ : ∀ g ∉ K, F 0 g = 0)
    (hh₀ : ∀ g ∉ K, ∀ t ∈ Icc (-1:ℝ) 1, H t g = 0)
    (hd : ∀ g t, HasDerivAt (fun s => F s g) (H t g) t) :
    HasDerivAt (fun t => ∫ g, F t g ∂ν) (∫ g, H 0 g ∂ν) 0 := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn hh.continuousOn
  have h₀ : Integrable (F 0) ν := by
    have hc := (hf 0).continuousOn.integrableOn_compact (μ := ν) hK
    rw [← integrable_indicator_iff hK.measurableSet] at hc
    rw [indicator_eq_self.mpr (show Function.support (F 0) ⊆ K from
      fun x hx => by_contra fun hh => hx (hf₀ _ hh))] at hc
    exact hc
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := H) (bound := K.indicator (fun _ => C)) (μ := ν)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) h₀
    (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun g t ht => ?_) ?_
    (Eventually.of_forall fun g t _ => hd g t)).2
  · by_cases hg : g ∈ K
    · rw [indicator_of_mem hg]
      exact hC (t,g) ⟨ht,hg⟩
    rw [indicator_of_notMem hg,hh₀ g hg t ht,norm_zero]
  · rw [integrable_indicator_iff hK.measurableSet]
    exact continuousOn_const.integrableOn_compact hK

end QINilpotent.PaperI.Areas
