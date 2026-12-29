module

public import QINilpotent.PaperI.ThresholdPair.Theorem
public import QINilpotent.PaperI.GaugeConstant.Normal

/-! The dyadic pairing criterion for powers with sum strictly less than one. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

open Threshold

theorem envelope {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Envelope (fun r => r ^ a) := by
  refine ⟨fun _ h => Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _,
    fun _ hx _ _ h => Real.rpow_le_rpow (le_trans zero_le_one hx) h ha,?_⟩
  intro x hx y hy hxy
  have hp := zero_lt_one.trans_le (show 1 ≤ x from hx)
  change y ^ a / y ≤ x ^ a / x
  rw [← Real.rpow_sub_one hp.ne',← Real.rpow_sub_one (hp.trans_le hxy).ne']
  exact Real.rpow_le_rpow_of_nonpos hp hxy (sub_nonpos.mpr ha')

theorem summable {a b : ℝ} (h : a+b < 1) :
    Summable (dyad (fun r => r ^ a) (fun r => r ^ b)) := by
  have e : (0:ℝ) < 2 := by norm_num
  have k := summable_geometric_of_lt_one (Real.rpow_nonneg e.le (a+b-1))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h))
  refine k.congr fun n => ?_
  rw [dyad,term,← Real.rpow_add (pow_pos e n),← Real.rpow_sub_one (pow_pos e n).ne',
    ← Real.rpow_natCast_mul e.le,← Real.rpow_mul_natCast e.le,mul_comm]

end QINilpotent.PaperI.Ambiguity
