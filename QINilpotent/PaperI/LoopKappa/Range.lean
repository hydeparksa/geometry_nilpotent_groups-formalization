module

public import QINilpotent.PaperI.LoopKappa.Weights

/-! The two-letter choice of scaling and the margins in the contradiction argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]

namespace Kappa
variable (f : Flag.Frame T ι)

omit [Fintype ι]
structure Range (f : Flag.Frame T ι) (i : ι) (h w a u : ℝ) : Prop where
  w₀ : 0 ≤ w
  low : 1 + w ≤ h
  high : h ≤ 3/2
  chosen : a = (h-1)/2 + half f i
  margin : h < a + u
  old : u < 1

namespace Range
variable {f} {i : ι} {h w a u : ℝ} (z : Range f i h w a u)
include z

theorem one : 1 ≤ h := by linarith [z.low,z.w₀]

theorem positive : 0 < a := by linarith [z.chosen,z.one,(bounds f i).1]

theorem twice : 2*a ≤ h := by linarith [z.chosen,(bounds f i).2]

theorem first : a + 1/2 ≤ h := by linarith [z.twice,z.one]

theorem raw : max (1/2) a < u := by
  exact max_lt (by linarith [z.first,z.margin]) (by linarith [z.twice,z.margin])

theorem time : max (1/2) a + 1/2 ≤ h := by
  rw [← max_add_add_right]
  exact max_le (by linarith [z.one]) z.first

theorem pair : 1 - half f i < u := by linarith [z.margin,z.chosen,z.one]

theorem mark : 1 - 2*half f i < u-a := by linarith [z.margin,z.chosen]

theorem fit : a ≤ ((f.w i:ℝ) + 1/2)/2 := by
  have hh := z.chosen
  unfold half at hh
  linarith [z.high]

end Range

end Kappa

end QINilpotent.PaperI.Loops
