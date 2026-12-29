module

public import QINilpotent.PaperI.HorizontalMetric.Graded
public import QINilpotent.PaperII.Shared.Blowup
public import QINilpotent.PaperI.GradedComparison.Surjective

/-! The homogeneous norm of a logarithm and the induced distance in logarithmic coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {B : Set G} {r : ℝ}

noncomputable def gauge (x : L) := (graded P).length (P.chart.exp x)

noncomputable def between (x y : L) := gauge P (P.prod 0 (-x) y)

theorem gauge_nonneg (x : L) : 0 ≤ gauge P x := (graded P).nonneg _

theorem gauge_zero : gauge P 0 = 0 := (graded P).length_one

theorem gauge_eq_zero {x : L} (h : gauge P x = 0) : x = 0 :=
  P.chart.exp.injective (((graded P).length_eq_zero h).trans P.chart.zero.symm)

theorem gauge_dil (hr : 0 < r) (x : L) : gauge P (P.dil r x) = r * gauge P x := by
  rw [gauge,gauge,← graded_scale P hr,(graded P).length_scale hr]

theorem gauge_dist (x : L) :
    let _ := (graded P).metric
    gauge P x = dist 1 (P.chart.exp x) := by
  let _ := (graded P).metric
  change _ = (graded P).length (1⁻¹ * P.chart.exp x)
  rw [inv_one,one_mul]
  rfl

theorem between_dist (x y : L) :
    let _ := (graded P).metric
    between P x y = dist (P.chart.exp x) (P.chart.exp y) := rfl

theorem gauge_cont : Continuous (gauge P) := by
  let _ := (graded P).metric
  have h : gauge P = fun x => dist 1 (P.chart.exp x) := funext (gauge_dist P)
  rw [h]
  exact continuous_const.dist P.chart.exp.continuous

theorem gauge_normal (n : ℕ) (g : G) : gauge P (P.normal n g) = dy n * gauge P (e.exp.symm g) :=
  gauge_dil P (dy_pos _) _

end QINilpotent.PaperI.Geometry
