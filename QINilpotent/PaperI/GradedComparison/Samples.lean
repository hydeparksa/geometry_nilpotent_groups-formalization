module

public import QINilpotent.PaperI.BallCoordinates.Displacement

/-! The filter of events whose probability tends to one. No simultaneous choice of exceptional null sets is necessary. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def samples (μ : Measure Ω) : Filter (ℕ × Ω) where
  sets := {s | Tendsto (fun n => μ {ω | (n,ω) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t h hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun _ => measure_mono (fun _ ht hs => ht (hst hs)))
  inter_sets := by
    intro s t hs ht
    change Tendsto _ _ _ at hs ht
    have hh := hs.add ht
    rw [add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le)
    intro n
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω h
    exact not_and_or.mp h

theorem samples_mem {s : Set (ℕ × Ω)} : s ∈ samples μ ↔
    Tendsto (fun n => μ {ω | (n,ω) ∉ s}) atTop (𝓝 0) := Iff.rfl

instance [IsProbabilityMeasure μ] : (samples μ).NeBot := by
  refine ⟨fun h => ?_⟩
  have he : ∅ ∈ samples μ := by rw [h]; simp
  have t := samples_mem.mp he
  simp only [notMem_empty,not_false_eq_true,Set.ofPred_true,measure_univ] at t
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)

theorem sample_index (μ : Measure Ω) : Tendsto Prod.fst (samples μ) atTop := by
  refine tendsto_atTop.2 fun k => samples_mem.mpr ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [hn]

theorem sample_ae {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) : ∀ᶠ z in samples μ, p z.2 :=
  by
    change Tendsto (fun _ : ℕ => μ {ω | ¬ p ω}) atTop (𝓝 0)
    rw [ae_iff.mp hp]
    exact tendsto_const_nhds

end QINilpotent.PaperI.Scaling
