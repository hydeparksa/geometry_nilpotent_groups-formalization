module

public import QINilpotent.PaperI.TracePositive.Theorem

/-! Choose all strict exponents at once. The same gap between the regular power and one half pays for both the endpoint cubics and the second increments. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops


structure Schedule (t₀ : ℝ) where
  t : ℝ
  p : ℝ
  h : ℝ
  c : ℝ
  q : ℝ
  d : ℝ
  reg : t₀ < t
  common : 3/4 < p
  mixed : 0 < h
  one : 1+h ≤ c
  low : p+h < c
  high : t+p < c
  other : 3/2 < q
  sum : p+c ≤ d
  rest : t+q ≤ d
  cheap : 1 < d
  strict : d < 2

namespace Schedule
variable {t₀ : ℝ} (z : Schedule t₀)

noncomputable def choose (h : t₀ < 1/2) : Schedule t₀ :=
  let u := min ((1/2-t₀)/8) (1/32)
  have hu : 0 < u := lt_min (by linarith) (by norm_num)
  have ha : u ≤ (1/2-t₀)/8 := min_le_left _ _
  have hb : u ≤ 1/32 := min_le_right _ _
  ⟨1/2-4*u,3/4+u,u,5/4-2*u,3/2+2*u,2-u,by linarith,by linarith,hu,by linarith,
    by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem cost : 1 < z.c := by linarith [z.one,z.mixed]
theorem short : z.c < 5/4 := by linarith [z.common,z.sum,z.strict]

end Schedule

end QINilpotent.PaperI.Traces
