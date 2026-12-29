module

public import QINilpotent.PaperI.ThresholdStrips.Product
public import QINilpotent.PaperI.ThresholdStrips.Factors
public import QINilpotent.PaperI.ThresholdStrips.Horizontal

/-! A common invariant is first independent of the vertical suspension by Fubini, then constant by density of horizontal translations. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Stack
variable {R : ℕ → ℝ} (P : Stack R)

variable {f : P.Ω → ℝ} (hf : Measurable f)
    (inv : ∀ g, ∀ᵐ p ∂P.measure, f (P.shift g p) = f p)

include hf inv

theorem vertical :
    ∃ F : Phase.G R → ℝ, Measurable F ∧ f =ᵐ[P.measure] F ∘ Prod.fst := by
  refine factors P.D.flow_measurable (fun _ => P.ergodic) hf (fun t => ?_)
  filter_upwards [inv ⟨0,t,0⟩] with p hp
  simpa only [shift,map_zero,add_zero] using hp

theorem invariant (h₂ : MemLp f 2 P.measure) :
    ∃ c : ℝ, ∀ᵐ p ∂P.measure, f p = c := by
  obtain ⟨F,hF,eq⟩ := P.vertical hf inv
  have hp : MeasurePreserving Prod.fst P.measure (Phase.law R) := measurePreserving_fst
  have hl : MemLp F 2 (Phase.law R) := by
    rw [← hp.map_eq,memLp_map_measure_iff hF.aestronglyMeasurable hp.measurable.aemeasurable]
    exact (memLp_congr_ae eq).mp h₂
  have hi (t : ℝ) : ∀ᵐ z ∂Phase.law R, F (z+Phase.line R t) = F z := by
    let g : H := ⟨t,0,0⟩
    have hh : ∀ᵐ p ∂P.measure, F (p.1 + Phase.line R t) = F p.1 := by
      filter_upwards [eq,inv g,(P.mp g).quasiMeasurePreserving.ae_eq_comp eq] with p a b c
      exact c.symm.trans (b.trans a)
    filter_upwards [ae_ae_of_ae_prod hh] with z hz
    exact hz.exists.choose_spec
  obtain ⟨c,hc⟩ := Phase.invariant R hF hl hi
  refine ⟨c,?_⟩
  filter_upwards [eq,hp.quasiMeasurePreserving.ae hc] with p h₁ h₂
  exact h₁.trans h₂

end Stack

end Threshold.Strips

end QINilpotent.PaperI
