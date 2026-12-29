module

public import QINilpotent.PaperI.LoopKappa.Ray
public import QINilpotent.PaperI.LoopKappa.Range
public import QINilpotent.PaperI.LoopSecond.Bounds

/-! Control of the mark in the second equation and of the old cost on the reader arm. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

namespace Kappa
variable {σ : DyadicLaw G} {w h a u : ℝ} {f : Flag.Frame T ι} {i : ι}
    (z : Range f i h w a u)
    (m : Measured σ R (Coordinates.frame f) (half f))
    (hf : Boxes μ σ (max (1/2) a) R.f)
    (I : Letter e σ S X a) (E : Equations R e X A) (hi : A.i = f.e i)
    (J : Letter e σ S Y 1) (F : Equations R e Y B) (hj : B.i = 0)
    {y : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}

include m

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] in
theorem mark (i : ι) :
    BoxCost (1 - 2*half f i) (sample σ (R.row ((T.T (f.e i)).flip (f.e i)))) := by
  refine m.row _ (fun x hx => T.middle_zero hx _ _) ?_
  intro j hj
  linarith [upper f i j i hj]

include z

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] in
theorem mark_cost :
    BoxCost (u-a) (sample σ (R.row ((T.T (f.e i)).flip (f.e i)))) :=
  fun _ hb => (mark m i _ hb).raise z.mark.le

variable [IsTopologicalGroup G]
include hf I E hi

theorem old_spatial {d : ℝ} (hd : 1 < d) :
    CostOn (Icc (0:ℝ) 1) d (fun n t => sample σ (R.second (f.e i)).field n (e.exp (t • X))) := by
  have hh := unmarked_cost E I m (f.e i) (fun j k hk =>
    (pair_left f i j k hk).trans z.pair.le) hf
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left _ _)) z.positive
    ((le_max_right _ _).trans_lt z.raw)
  have he : a*(u/a) ≤ d := by rw [mul_div_cancel₀ _ z.positive.ne']; exact z.old.le.trans hd.le
  refine second_half I E (f.e i) hh he (b := (u-a)/a) ?_ ?_
  · rw [hi]
    have hu := (le_max_right _ _).trans_lt z.raw
    exact ray_of_box I (mark_cost z m) z.positive
      (div_nonneg (sub_nonneg.mpr hu.le) z.positive.le) (mul_div_cancel₀ _ z.positive.ne').ge
  rw [mul_add,mul_one,mul_div_cancel₀ _ z.positive.ne']
  linarith [z.old]

end Kappa

end QINilpotent.PaperI.Loops
