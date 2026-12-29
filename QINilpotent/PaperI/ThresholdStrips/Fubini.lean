module

public import QINilpotent.PaperI.ThresholdStrips.Preserve

/-! A measurable function constant along almost every fibre factors measurably through the other coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [SFinite ν]

theorem measurable_fibres {p : A → B → Prop} (hp : MeasurableSet {z : A × B | p z.1 z.2}) :
    MeasurableSet {a | ∀ᵐ b ∂ν, p a b} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left hp.compl) measurable_const

theorem factor [SFinite μ] [NeZero ν] {F : A × B → ℝ} (hf : Measurable F)
    (h : ∀ᵐ a ∂μ, ∃ t, ∀ᵐ b ∂ν, F (a,b) = t) :
    ∃ G : A → ℝ, Measurable G ∧ F =ᵐ[μ.prod ν] G ∘ Prod.fst := by
  have he : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂ν, F (a,c) = F (a,b) := by
    filter_upwards [h] with a ha
    obtain ⟨t,ht⟩ := ha
    filter_upwards [ht] with b hb
    exact hb.symm ▸ ht
  have hm : MeasurableSet {z : A × B | ∀ᵐ c ∂ν, F (z.1,c) = F z} :=
    measurable_fibres (p := fun z c => F (z.1,c) = F z)
      (measurableSet_eq_fun (hf.comp (measurable_fst.fst.prodMk measurable_snd))
        (hf.comp measurable_fst))
  obtain ⟨b,hb⟩ := ((ae_ae_comm (p := fun a b => ∀ᵐ c ∂ν, F (a,c) = F (a,b)) hm).mp he).exists
  refine ⟨fun a => F (a,b),hf.comp (measurable_id.prodMk measurable_const),?_⟩
  exact (ae_prod_iff_ae_ae (measurableSet_eq_fun hf
    (hf.comp (measurable_fst.prodMk measurable_const)))).mpr hb

theorem constant_line {f : ℝ → ℝ}
    (h : ∀ᵐ u : ℝ, ∀ᵐ t : ℝ, f (u+t) = f u) : ∃ t, ∀ᵐ y, f y = t := by
  obtain ⟨u,hu⟩ := h.exists
  refine ⟨f u,?_⟩
  have hh := (measurePreserving_add_left (volume : Measure ℝ) (-u)).quasiMeasurePreserving.ae hu
  simpa only [add_neg_cancel_left] using hh

end Threshold.Strips

end QINilpotent.PaperI
