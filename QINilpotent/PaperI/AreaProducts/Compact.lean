module

public import QINilpotent.PaperI.AreaProducts.Regular

/-! Uniform bounds on compact sets and a criterion for continuity in every moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Hilbert μ} {x : Hilbert μ}

theorem Bound.neg {K : ℝ≥0∞ → ℝ} (h : Bound K x) : Bound K (-x) := by
  simpa using h.smul (-1)

theorem Regular.compact (h : Regular f) {B : Set X} (hB : IsCompact B) :
    ∃ K : ℝ≥0∞ → ℝ, ∀ t ∈ B, Bound K (f t) := by
  refine ⟨fun p => sSup ((fun t => size p (f t)) '' B), fun t ht =>
    ⟨h.all t,fun p hp he => ?_⟩⟩
  have hc : Continuous (fun t => size p (f t)) :=
    continuous_iff_continuousAt.mpr fun s => (h s).norm (le_trans (by norm_num) hp) he
  exact le_csSup (hB.bddAbove_image hc.continuousOn) (mem_image_of_mem _ ht)

theorem Regular.of_continuous [IsProbabilityMeasure μ] (hc : Continuous f)
    (hu : ∀ t, ∃ K : ℝ≥0∞ → ℝ, ∀ᶠ s in 𝓝 t, Bound K (f s)) : Regular f := by
  intro t
  obtain ⟨K,hK⟩ := hu t
  apply Approaches.of_two hK.self_of_nhds.all (hK.mono fun _ h => h.all)
  · have hh := tendsto_iff_norm_sub_tendsto_zero.mp (hc.tendsto t)
    apply hh.congr'
    exact Eventually.of_forall fun s =>
      (size_two _).symm.trans (lp_ae _ (Lp.coeFn_sub _ _))
  · intro p _ ht
    rcases le_total 2 p with hp | hp
    · exact ⟨K p,hK.mono fun _ h => h.le p hp ht⟩
    · exact ⟨K 2,hK.mono fun _ h =>
        (Scaling.mono hp (Lp.memLp _)).trans (h.le _ le_rfl (by simp))⟩

theorem Flow.orbit [IsProbabilityMeasure μ] (U : Flow μ) (h : All x) :
    Regular (fun t => U.T t x) :=
  .of_continuous (U.continuous x) fun _ => ⟨fun p => size p x,
    Eventually.of_forall fun t => U.bound t ⟨h,fun _ _ _ => le_rfl⟩⟩

end QINilpotent.PaperI.Areas
