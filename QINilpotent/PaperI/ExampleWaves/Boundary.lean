module

public import QINilpotent.PaperI.ExampleWaves.Average

/-! The two boundary terms on a strip vanish by periodicity and by support, respectively. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

open MeasureTheory

variable {f : Plane → ℝ}

noncomputable def direction (f : Plane → ℝ) (v p : Plane) := fderiv ℝ f p v

theorem direction_cont (h : Strip f) (v : Plane) : Continuous (direction f v) :=
  h.diff.smooth.continuous.clm_apply continuous_const

theorem no_horizontal (h : Strip f) : avg (direction f i) = 0 := by
  rw [avg_outer (direction_cont h i)]
  have he (y : ℝ) : circle (fun x => direction f i (x,y)) = 0 := by
    have d (x : ℝ) : HasDerivAt (fun t => f (t,y)) (direction f i (x,y)) x :=
      ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ y)))
    have c := (direction_cont h i).comp (continuous_id.prodMk (continuous_const (y := y)))
    rw [circle,ftc (by positivity) d c,show f (2*π,y) = f (0,y) by simpa using h.period 0 y,
      sub_self,mul_zero]
  simp only [he,integral_zero]

theorem no_vertical (h : Strip f) : avg (direction f j) = 0 := by
  rw [avg_inner (direction_cont h j)]
  have he (x : ℝ) : (∫ y in Ico (0:ℝ) 1, direction f j (x,y)) = 0 := by
    have d (y : ℝ) : HasDerivAt (fun t => f (x,t)) (direction f j (x,y)) y :=
      ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' y)))
    have c := (direction_cont h j).comp ((continuous_const (y := x)).prodMk continuous_id)
    rw [ftc zero_le_one d c,h.flat _ (by norm_num [middle]),h.flat _ (by norm_num [middle]),
      sub_zero]
  simp only [he,circle_const]

end QINilpotent.PaperI.Examples.Contact.Waves
