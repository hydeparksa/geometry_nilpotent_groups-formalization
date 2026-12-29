module

public import QINilpotent.PaperI.ThresholdStrips.Fubini

/-! Lift orbit invariants to the cylinder. Fubini eliminates the real coordinate, and the deck transformation reduces what remains to the ergodicity of the base. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Roof
variable {A : Type} [MeasurableSpace A] {μ : Measure A} (D : Roof μ)

variable [IsProbabilityMeasure μ]

theorem ae_rep {p : D.cell → Prop} (hp : ∀ᵐ q ∂D.raw, p q) :
    ∀ᵐ a ∂μ.prod volume, p (D.rep a) := by
  rw [ae_iff,D.raw_apply] at hp
  rw [ae_iff]
  change μ.prod volume (D.rep ⁻¹' {q | ¬ p q}) = 0
  rw [D.rep_preimage]
  exact measure_iUnion_null fun n => (D.mp_deck n).quasiMeasurePreserving.preimage_null hp

theorem invariant {f : D.cell → ℝ} (hf : Measurable f)
    (inv : ∀ᵐ t : ℝ, ∀ᵐ q ∂D.raw, f (D.flow t q) = f q) :
    ∃ c : ℝ, ∀ᵐ q ∂D.raw, f q = c := by
  let F := f ∘ D.rep
  have hm : Measurable F := hf.comp D.rep_measurable
  have hi : ∀ᵐ t : ℝ, ∀ᵐ p ∂μ.prod volume, F (move t p) = F p := by
    filter_upwards [inv] with t ht
    filter_upwards [D.ae_rep ht] with p hp
    rwa [D.flow_rep] at hp
  have he : ∀ᵐ p ∂μ.prod volume, ∀ᵐ t : ℝ, F (move t p) = F p :=
    (ae_ae_comm (p := fun t p => F (move t p) = F p)
      (measurableSet_eq_fun (hm.comp (show Measurable (fun z : ℝ × (A × ℝ) =>
        move z.1 z.2) by unfold move; fun_prop)) (hm.comp measurable_snd))).mp hi
  obtain ⟨G,hG,eG⟩ := factor (μ := μ) (ν := volume) hm (by
    filter_upwards [ae_ae_of_ae_prod he] with a ha
    exact constant_line (f := fun y => F (a,y)) ha)
  have hg : G ∘ D.T =ᵐ[μ] G := by
    have hh : ∀ᵐ p : A × ℝ ∂μ.prod volume, G (D.T p.1) = G p.1 := by
      filter_upwards [eG,D.mp.quasiMeasurePreserving.ae_eq_comp eG] with p h₁ h₂
      have hh : F (D.slide p) = F p :=
        congrArg f (show D.rep (D.slide p) = D.rep p by
          have := D.rep_deck p 1
          rwa [zpow_one] at this)
      exact h₂.symm.trans (hh.trans h₁)
    filter_upwards [ae_ae_of_ae_prod hh] with a ha
    exact ha.exists.choose_spec
  obtain ⟨c,hc⟩ := D.erg.ae_eq_const_of_ae_eq_comp₀ hG.nullMeasurable hg
  have ht : ∀ᵐ p ∂μ.prod volume, F p = c :=
    eG.trans (quasiMeasurePreserving_fst.ae_eq_comp hc)
  refine ⟨c,?_⟩
  filter_upwards [D.proj.quasiMeasurePreserving.ae (ae_restrict_of_ae ht)] with q hq
  simpa only [F,Function.comp_apply,D.rep_self] using hq

end Roof

end Threshold.Strips

end QINilpotent.PaperI
