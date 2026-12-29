module

public import QINilpotent.PaperI.AreaCommute.Compact

/-! Directional derivatives and products along translated lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Y Z : L}
    {f u v x y z u' v' : G → Hilbert μ} {φ : Kernel e}


def DAlong (e : ExpChart G L) (Y : L) (f x : G → Hilbert μ) :=
  ∀ g, HasDerivAt (fun t : ℝ => f (g * e.exp (t • Y))) (x g) 0

def Crosses (e : ExpChart G L) (Y Z : L) (v : G → Hilbert μ) :=
  ∀ g (t s : ℝ), v (g * e.exp (s • Z) * e.exp (t • Y)) =
    v (g * e.exp (t • Y) * e.exp (s • Z))

theorem move_cont (e : ExpChart G L) (Y : L) (t : ℝ) :
    Continuous (fun g => g * e.exp (t • Y)) :=
  continuous_id.mul continuous_const

omit [IsTopologicalGroup G] in
theorem Crosses.translated (hc : Crosses e Y Z v) (hd : DAlong e Z v z) (t : ℝ) :
    DAlong e Z (fun g => along e Y v g t) (fun g => along e Y z g t) := by
  intro g
  simp only [along,hc g t]
  exact hd _

theorem product_zero {a : Hilbert μ} (ha : All a) : product a 0 = 0 := by
  simpa only [zero_smul] using product_smul ha ha 0

variable [IsProbabilityMeasure μ]

theorem DAlong.sum_product (hu : Regular u) (hv : Regular v)
    (hx : Regular x) (hy : Regular y) (du : DAlong e Y u x) (dv : DAlong e Y v y) :
    DAlong e Y (fun g => product (u g) (v g))
      (fun g => product (x g) (v g) + product (u g) (y g)) :=
  line_product hu.all hv.all hx hy du dv

theorem DAlong.moving (hu : Regular u) (hx : Regular x) (du : DAlong e Y u x)
    (g : G) {b : Hilbert μ} (hb : All b) (t : ℝ) :
    HasDerivAt (fun r => product (along e Y u g r) b) (product (along e Y x g t) b) t := by
  have hh : DAlong e Y (fun _ => b) (fun _ => 0) := fun _ => hasDerivAt_const _ _
  have hd := du.sum_product hu (Regular.fixed hb) hx (Regular.fixed Bound.zero.all) hh
  unfold DAlong at hd
  simpa only [along,product_zero (hu.all _),add_zero] using! line_derivative (e := e) (X := Y) (f := fun g => product (u g) b)
      (h := fun g => product (x g) b + product (u g) 0) hd g t

omit [IsProbabilityMeasure μ] in
theorem DAlong.product_test (law : smoothLaw e) (du : DAlong e Y u x) (φ : Kernel e) :
    DAlong e Y (fun g => φ.val g • u g)
      (fun g => φ.val g • x g + (testField law univ Y φ).val g • u g) := by
  intro g
  simpa only [Pi.smul_apply,zero_smul,e.zero,mul_one] using!
    (field_line law (test_smooth φ) g Y 0).smul (du g)

end QINilpotent.PaperI.Areas
