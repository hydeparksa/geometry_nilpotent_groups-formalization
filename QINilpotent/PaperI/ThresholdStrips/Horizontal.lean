module

public import QINilpotent.PaperI.ThresholdStrips.Marginal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Translation invariance along the horizontal line extends in L² to the compact group. Haar invariance then forces a constant. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Phase
variable (R : ℕ → ℝ)

theorem invariant {f : G R → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 (law R))
    (inv : ∀ t : ℝ, ∀ᵐ z ∂law R, f (z + line R t) = f z) :
    ∃ c : ℝ, ∀ᵐ z ∂law R, f z = c := by
  let ψ : G R → C(G R,G R) := fun y => ⟨fun z => z+y,continuous_id.add continuous_const⟩
  have hc : Continuous ψ :=
    ContinuousMap.continuous_of_continuous_uncurry ψ (continuous_snd.add continuous_fst)
  have pres (y : G R) : MeasurePreserving (ψ y) (law R) (law R) := measurePreserving_add_right _ _
  let u := h₂.toLp f
  let T (y : G R) := Lp.compMeasurePreserving (ψ y) (pres y) u
  have hT : Continuous T :=
    (continuous_const (y := u)).compMeasurePreservingLp hc pres (by simp)
  have he (y : G R) : ⇑(T y) =ᵐ[law R] fun z => f (z+y) :=
    (Lp.coeFn_compMeasurePreserving u (pres y)).trans
      ((pres y).quasiMeasurePreserving.ae_eq_comp h₂.coeFn_toLp)
  have hh (y : G R) : T y = u :=
    (dense R).induction_on (p := fun y => T y = u) y
      (isClosed_eq hT continuous_const) fun t =>
        Lp.ext ((he (line R t)).trans (EventuallyEq.trans (show (fun z => f (z+line R t)) =ᵐ[law R] f from inv t) h₂.coeFn_toLp.symm))
  have hi : ∀ᵐ y ∂law R, ∀ᵐ z ∂law R, f (z+y) = f z := by
    refine ae_of_all _ fun y => ?_
    have h := he y
    rw [hh] at h
    exact h.symm.trans h₂.coeFn_toLp
  obtain ⟨z,hz⟩ := ((ae_ae_comm (p := fun y z => f (z+y) = f z)
    (measurableSet_eq_fun (hf.comp (continuous_snd.add continuous_fst).measurable)
      (hf.comp measurable_snd))).mp hi).exists
  refine ⟨f z,?_⟩
  have hs := (measurePreserving_add_left (law R) (-z)).quasiMeasurePreserving.ae hz
  simpa only [add_neg_cancel_left] using hs

end Phase

end Threshold.Strips

end QINilpotent.PaperI
