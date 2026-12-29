module

public import QINilpotent.PaperI.LoopProjected.Area

/-! A passive marking reserves at least one unit of the sum of tensor weights. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
    (f : Flag.Frame T ι) {d : ℝ} (hd : 0 ≤ d)

include hd
omit [Fintype ι] in
theorem fee_le (i : ι) : fee f d i ≤ d :=
  mul_le_of_le_one_right hd (by exact_mod_cast (f.bounds i).2)

theorem fee_total (i j k : ι) (h : T.T ((Coordinates.frame f).e i)
    ((Coordinates.frame f).e j) ((Coordinates.frame f).e k) ≠ 0) :
    fee f d i + fee f d j + fee f d k ≤ 2*d := by
  have hh : (f.w i:ℝ) + (f.w j:ℝ) + (f.w k:ℝ) ≤ 2 := by
    exact_mod_cast f.upper (i := i) (j := j) (k := k) h
  simp only [fee,← mul_add]
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left hh hd

theorem fee_passive {x : U} (hx : x ∈ T.first) (i j : ι)
    (h : T.T ((Coordinates.frame f).e i) ((Coordinates.frame f).e j) x ≠ 0) :
    fee f d i + fee f d j ≤ d := by
  have hh : f.w i + f.w j ≤ 1 := by
    by_contra! hlt
    exact h (f.above_two (f.in_layer rfl) (f.in_layer rfl) (f.first_le hx) (by linarith))
  rw [fee,fee,← mul_add]
  exact mul_le_of_le_one_right hd (by exact_mod_cast hh)

end QINilpotent.PaperI.Loops
