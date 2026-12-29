module

public import QINilpotent.PaperI.LoopStrict.Lower

/-! The two opposite comparisons give strict improvements even at a zero endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

structure Strict (α t s : ℝ) : Prop where
  ratio : α ∈ Ioc (1:ℝ) 2
  whole : t ∈ Icc (0:ℝ) (1/2)
  passive : s ∈ Icc (0:ℝ) (1/3)
  lower : t/(2-t) ≤ s
  upper : s ≤ t/(1+α*t)

namespace Strict
variable {α t s : ℝ} (z : Strict α t s)
include z

theorem t_le : t ≤ 1/(1+α) := by
  have ha : 0 < α := by linarith [z.ratio.1]
  have ht := z.whole
  rw [le_div_iff₀ (by positivity)]
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he,zero_mul]; norm_num
  have hh := z.lower.trans z.upper
  rw [div_le_div_iff₀ (by linarith [ht.2] : 0 < 2-t) (by positivity)] at hh
  have := le_of_mul_le_mul_left hh hp
  nlinarith

theorem s_le : s ≤ 1/(1+2*α) := by
  have ha : 0 < α := by linarith [z.ratio.1]
  refine z.upper.trans ((fraction_mono ha.le z.whole.1 z.t_le).trans_eq ?_)
  field_simp
  ring

theorem t_lt : t < 1/2 := z.t_le.trans_lt
  (one_div_lt_one_div_of_lt (by norm_num) (by linarith [z.ratio.1]))

theorem s_lt : s < 1/3 := z.s_le.trans_lt
  (one_div_lt_one_div_of_lt (by norm_num) (by linarith [z.ratio.1]))

end Strict

end QINilpotent.PaperI.Loops
