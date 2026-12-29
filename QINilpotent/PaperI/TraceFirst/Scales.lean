module

public import QINilpotent.PaperI.TraceSource.Initial

/-! Place the reader just below the larger one-sided exponent. The ordinary endpoint one remains available even when it is the infimum. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
namespace First

structure Scales (a r h m : ℝ) : Prop where
  low : 1/2 < a
  gap : a < r
  high : r < 1
  nonneg : 0 ≤ h
  cheap : 1+h < 2*a
  order : a ≤ m
  cap : m ≤ 1
  pair : m+1/2 < 2*a

namespace Scales
variable {a r h m : ℝ} (z : Scales a r h m)
include z

theorem positive : 0 < a := by linarith [z.low]
theorem small : a < 1 := z.gap.trans z.high
theorem inner : h ≤ a := by linarith [z.cheap,z.small]
theorem height : 2 < 1 + (a+r) := by linarith [z.low,z.gap]
theorem above : 2*a < a+r := by linarith [z.gap]

end Scales

theorem choose {h₀ m₀ : ℝ} (hh : 0 ≤ h₀) (hm : m₀ ≤ 1) (bad : (1+h₀)/2 < m₀) :
    ∃ a r h v, h₀ < h ∧ m₀ < v ∧ r < m₀ ∧ Scales a r h (min 1 v) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt bad (show (m₀+1/2)/2 < m₀ by linarith))
  obtain ⟨h,hh',hh''⟩ := exists_between
    (show h₀ < 2*a-1 by linarith [(le_max_left _ _).trans_lt ha])
  obtain ⟨v,hv,hv'⟩ := exists_between
    (show m₀ < 2*a-1/2 by linarith [(le_max_right _ _).trans_lt ha])
  obtain ⟨r,hr,hr'⟩ := exists_between ha'
  refine ⟨a,r,h,v,hh',hv,hr',⟨by linarith,hr,hr'.trans_le hm,hh.trans hh'.le,by linarith,
    le_min (ha'.le.trans hm) (ha'.le.trans hv.le),min_le_left _ _,?_⟩⟩
  linarith [min_le_right (1:ℝ) v]

noncomputable def scale (a : ℝ) : Option Bool → ℝ
  | none => a
  | some _ => 1

end First

end QINilpotent.PaperI.Traces
