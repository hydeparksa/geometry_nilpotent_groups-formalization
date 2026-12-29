module

public import QINilpotent.PaperI.LoopList.Free
public import QINilpotent.PaperI.PowerPhysical.Theorem

/-! Half of each tensor weight is the exponent on a derived arm. -/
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

noncomputable def half (i : ι) := (f.w i : ℝ) / 2

omit [Fintype ι] in
theorem bounds (i : ι) : half f i ∈ Icc (1/4:ℝ) (1/2) := by
  have hh : ((1/2:ℚ):ℝ) ≤ (f.w i:ℝ) := Rat.cast_le.mpr (f.bounds i).1
  have hu : (f.w i:ℝ) ≤ ((1:ℚ):ℝ) := Rat.cast_le.mpr (f.bounds i).2
  norm_num at hh hu
  unfold half
  constructor <;> linarith

theorem upper (i j k : ι) (h : T.T ((Coordinates.frame f).e i)
    ((Coordinates.frame f).e j) ((Coordinates.frame f).e k) ≠ 0) :
    half f i + half f j + half f k ≤ 1 := by
  have hh : (f.w i:ℝ) + (f.w j:ℝ) + (f.w k:ℝ) ≤ 2 := by
    exact_mod_cast f.upper (i := i) (j := j) (k := k) h
  unfold half
  linarith

theorem pair_left (i j k : ι) (h : T.T (f.e i)
    ((Coordinates.frame f).e j) ((Coordinates.frame f).e k) ≠ 0) :
    half f j + half f k ≤ 1 - half f i := by
  linarith [upper f i j k h]

theorem pair_right (i j k : ι) (h : T.T ((Coordinates.frame f).e j)
    ((Coordinates.frame f).e k) (f.e i) ≠ 0) :
    half f j + half f k ≤ 1 - half f i := by
  linarith [upper f j k i h]

end Kappa

end QINilpotent.PaperI.Loops
