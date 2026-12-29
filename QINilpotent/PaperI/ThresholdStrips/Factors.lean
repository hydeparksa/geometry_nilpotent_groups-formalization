module

public import QINilpotent.PaperI.ThresholdStrips.Fubini

/-! The ergodicity of one factor disintegrates invariant functions over the other. The exceptional set of times is allowed to be null. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem factors {flow : ℝ → B → B} (hm : Measurable (Function.uncurry flow))
    (erg : ∀ F : B → ℝ, Measurable F → (∀ᵐ t : ℝ, ∀ᵐ b ∂ν, F (flow t b) = F b) →
      ∃ c : ℝ, ∀ᵐ b ∂ν, F b = c)
    {f : A × B → ℝ} (hf : Measurable f)
    (inv : ∀ t : ℝ, ∀ᵐ p ∂μ.prod ν, f (p.1,flow t p.2) = f p) :
    ∃ F : A → ℝ, Measurable F ∧ f =ᵐ[μ.prod ν] F ∘ Prod.fst := by
  let Q : ℝ → A → B → Prop := fun t z p => f (z,flow t p) = f (z,p)
  have he : ∀ᵐ t : ℝ, ∀ᵐ z ∂μ, ∀ᵐ p ∂ν, Q t z p :=
    ae_of_all _ fun t => ae_ae_of_ae_prod (inv t)
  have hh : MeasurableSet {w : ℝ × A | ∀ᵐ p ∂ν, Q w.1 w.2 p} :=
    measurable_fibres (p := fun (w : ℝ × A) p => Q w.1 w.2 p) (measurableSet_eq_fun
      (hf.comp (measurable_fst.snd.prodMk
        (hm.comp (measurable_fst.fst.prodMk measurable_snd))))
      (hf.comp (measurable_fst.snd.prodMk measurable_snd)))
  have hi := (ae_ae_comm (p := fun t z => ∀ᵐ p ∂ν, Q t z p) hh).mp he
  refine factor hf ?_
  filter_upwards [hi] with z hz
  exact erg (fun p => f (z,p)) (hf.comp measurable_prodMk_left) hz

end Threshold.Strips

end QINilpotent.PaperI
