module

public import QINilpotent.PaperI.LoopStrict.Upper
public import QINilpotent.PaperI.LoopSecond.Auto

/-! A pair measured against any fixed vector uses at most three halves of the ordinary weight. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]

theorem fee_pair (f : Flag.Frame T ι) {a : ℝ} (ha : 0 ≤ a) (x : U) (i j : ι)
    (h : T.T x ((Coordinates.frame f).e i) ((Coordinates.frame f).e j) ≠ 0) :
    fee f (2*a/3) i + fee f (2*a/3) j ≤ a := by
  obtain ⟨k,hk⟩ : ∃ k, T.T (f.e k) ((Coordinates.frame f).e i) ((Coordinates.frame f).e j) ≠ 0 := by
    by_contra! h₀
    have hh : (T.T.flip (f.e i)).flip (f.e j) = 0 := f.e.ext fun k => h₀ k
    exact h (DFunLike.congr_fun hh x)
  have he := Kappa.pair_left f k i j hk
  have hh := (Kappa.bounds f k).1
  unfold Kappa.half at *
  unfold fee
  nlinarith [mul_le_mul_of_nonneg_left (show (f.w i:ℝ)+(f.w j:ℝ) ≤ 3/2 by linarith) ha]

end QINilpotent.PaperI.Loops
