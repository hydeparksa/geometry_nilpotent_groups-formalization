module

public import QINilpotent.PaperI.ThresholdStrips.Stack

/-! The normalised suspension is ergodic, preserves probability and moves continuously at a typical point of the strip interior. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Stack
variable {R : ℕ → ℝ} (P : Stack R)

theorem flow_mp (t : ℝ) : MeasurePreserving (P.D.flow t) P.law P.law :=
  (P.D.flow_mp t).smul_measure _

theorem flow_cont :
    ∀ᵐ q ∂P.law, ContinuousAt (fun t => P.D.flow t q) 0 :=
  ae_smul_measure (P.D.ae_positive.mono fun q hq => P.D.flow_cont q hq) _

theorem ergodic {f : P.B → ℝ} (hf : Measurable f)
    (inv : ∀ᵐ t : ℝ, ∀ᵐ q ∂P.law, f (P.D.flow t q) = f q) :
    ∃ c : ℝ, ∀ᵐ q ∂P.law, f q = c := by
  obtain ⟨c,hc⟩ := P.D.invariant hf (by
    filter_upwards [inv] with t ht
    rw [ae_iff,law,smul_apply,smul_eq_mul] at ht
    exact ae_iff.mpr ((mul_eq_zero.mp ht).resolve_left (ENNReal.ofReal_pos.mpr P.W.hd).ne'))
  exact ⟨c,ae_smul_measure hc _⟩

theorem same (q : P.B) (t : ℝ) (here : P.height q + t ∈ Ico 0 (R (P.kind q))) :
    P.kind (P.D.flow t q) = P.kind q ∧ P.height (P.D.flow t q) = P.height q + t := by
  rw [kind,← P.read] at here
  have he := P.D.flow_here t q here
  simp only [kind,height,he,and_self]

end Stack

end Threshold.Strips

end QINilpotent.PaperI
