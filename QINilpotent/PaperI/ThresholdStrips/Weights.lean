module

public import QINilpotent.PaperI.ThresholdStrips.Partition
public import QINilpotent.PaperI.ThresholdStrips.Heights
public import QINilpotent.PaperI.ThresholdStrips.Ergodic

/-! Normalise the base lengths and the roof law separately. Their ratio accounts for the greater chance of seeing a wide strip. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

noncomputable def weight (R : ℕ → ℝ) (i : ℕ) := (R i)^(-(1/2:ℝ))

structure Weights (R : ℕ → ℝ) where
  p : ℕ → ℝ
  pos : ∀ i, 0 < p i
  sum : HasSum p 1
  C : ℝ
  hC : 0 < C
  d : ℝ
  hd : 0 < d
  law : ∀ i, d*p i * R i = C * weight R i
  total : HasSum (fun i => C * weight R i) 1

variable {R : ℕ → ℝ}

theorem weight_pos (ge : ∀ i, 1 ≤ R i) (i : ℕ) : 0 < weight R i :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (ge i)) _

theorem weights (ge : ∀ i, 1 ≤ R i) (hs : Summable (weight R)) :
    Nonempty (Weights R) := by
  let f := fun i => weight R i / R i
  have hp (i) : 0 < R i := zero_lt_one.trans_le (ge i)
  have hw := weight_pos ge
  have hf (i) : 0 < f i := div_pos (hw i) (hp i)
  have sum : Summable f := hs.of_nonneg_of_le (fun i => (hf i).le)
    (fun i => div_le_self (hw i).le (ge i))
  let a := ∑' i, f i
  let b := ∑' i, weight R i
  have ha : 0 < a := sum.tsum_pos (fun i => (hf i).le) 0 (hf 0)
  have hb : 0 < b := hs.tsum_pos (fun i => (hw i).le) 0 (hw 0)
  refine ⟨fun i => f i / a, fun i => div_pos (hf i) ha, ?_, b⁻¹, inv_pos.mpr hb,
    a / b,div_pos ha hb,fun i => ?_,?_⟩
  · have hh := sum.hasSum.div_const a
    rwa [show (∑' i, f i) / a = 1 from div_self ha.ne'] at hh
  · unfold f
    field_simp [ha.ne',hb.ne',(hp i).ne']
  have hh := hs.hasSum.mul_left b⁻¹
  rwa [show b⁻¹ * (∑' i, weight R i) = 1 from inv_mul_cancel₀ hb.ne'] at hh

end Threshold.Strips

end QINilpotent.PaperI
