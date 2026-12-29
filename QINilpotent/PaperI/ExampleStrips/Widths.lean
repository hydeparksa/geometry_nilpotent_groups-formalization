module

public import QINilpotent.PaperI.ExampleLaw.Limit
public import QINilpotent.PaperI.ExampleWaves.Constant
public import QINilpotent.PaperI.ThresholdCuts.Theorem
public import QINilpotent.PaperI.ThresholdStrips.Theorem

/-! Dyadic widths shifted by one irrational number. Distinct periods are incommensurable and the suspension has finite mass. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal


noncomputable def α : ℝ := √2 / 2
noncomputable def R (k : ℕ) := (2:ℝ)^(k+1) - α

theorem alpha_pos : 0 < α := by unfold α; positivity
theorem alpha_lt : α < 1 := by
  unfold α
  have := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr (by norm_num : (2:ℝ)<2^2)
  linarith

theorem alpha_irr : Irrational α := by
  simpa [α] using irrational_sqrt_two.div_natCast (m := 2) (by decide)

theorem lower (k : ℕ) : (2:ℝ)^k ≤ R k := by
  unfold R
  rw [pow_succ]
  linarith [alpha_lt,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := k)]

theorem ge (k : ℕ) : 1 ≤ R k := (one_le_pow₀ (by norm_num)).trans (lower k)
theorem pos (k : ℕ) : 0 < R k := zero_lt_one.trans_le (ge k)
theorem upper (k : ℕ) : R k < (2:ℝ)^(k+1) := sub_lt_self _ alpha_pos

theorem irr (i j : ℕ) (ne : i ≠ j) : Irrational (R i / R j) := by
  rintro ⟨q,hq⟩
  have he := (eq_div_iff (pos j).ne').mp hq
  have h : q ≠ 1 := by
    intro h
    rw [h,R,R,Rat.cast_one,one_mul] at he
    exact ne ((Nat.add_right_cancel ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective
      (sub_left_inj.mp he.symm))))
  refine (alpha_irr.ratCast_mul (sub_ne_zero.mpr h)).ne_rat
    (q*2^(j+1)-2^(i+1)) ?_
  push_cast
  unfold R at he
  linarith

theorem summable : Summable (fun k => R k ^ (-(1/2:ℝ))) := by
  have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2)
    (by norm_num : -(1/2:ℝ)<0)
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (pos i).le _)
    (fun i => ?_) (summable_geometric_of_lt_one (by positivity) h)
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num)]
  rw [Real.rpow_neg (pos i).le,Real.rpow_neg (by positivity)]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos (pos i) _) (by positivity)).mpr
    (Real.rpow_le_rpow (by positivity) (lower i) (by norm_num))

theorem law : Nonempty (Law R) := Threshold.Strips.exists_law R ge summable

end QINilpotent.PaperI.Examples.Strips
