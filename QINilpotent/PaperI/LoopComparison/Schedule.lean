module

public import QINilpotent.PaperI.LoopProjected.Deletion

/-! The two strict margins for the return on the spatial letter control all intermediate costs. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}

structure Schedule (b d u w : ℝ) : Prop where
  low : 4/3 < b
  high : b < 2
  first : b/2 ≤ d
  last : d ≤ 1
  nonneg : 0 ≤ w
  young : b*w < u
  old : 1 + d < b + u
  target : u < 1

namespace Schedule
variable {b d u w : ℝ} (z : Schedule b d u w)
include z

theorem positive : 0 < b := by linarith [z.low]
theorem positive_u : 0 < u := (mul_nonneg z.positive.le z.nonneg).trans_lt z.young
theorem interval : d ∈ Icc (2/3:ℝ) 1 := ⟨by linarith [z.first,z.low],z.last⟩
theorem cost : d ∈ Icc (0:ℝ) 1 := ⟨by linarith [z.interval.1],z.last⟩

theorem gap : ∃ q : ℝ, 1 + d < q ∧ b+b*w < q ∧ q < b+u := by
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt z.old (add_lt_add_right z.young b))
  exact ⟨q,(le_max_left _ _).trans_lt hq,(le_max_right _ _).trans_lt hq,hq'⟩

theorem product (f : Flag.Frame T ι) (i : ι) {q : ℝ}
    (ho : 1+d < q) (hy : b+b*w < q) :
    1 - (f.w i:ℝ)/2 + w/2 < (q - fee f d i)/b := by
  have hh : (f.w i:ℝ) ≤ 1 := by exact_mod_cast (f.bounds i).2
  rw [lt_div_iff₀ z.positive,fee]
  nlinarith [z.last,mul_le_of_le_one_right (sub_nonneg.mpr z.first) hh]

end Schedule

end QINilpotent.PaperI.Loops
