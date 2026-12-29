module

public import QINilpotent.PaperI.AreaCosts.Rules

/-! The two bounds of (areas) in Paper I §4, in physical time on the arm. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Flow
variable [IsProbabilityMeasure μ] (U : Flow μ) {x y z : Hilbert μ} {u v w d : ℝ}

abbrev Fresh (U : Flow μ) (u : ℝ) (x : Hilbert μ) :=
  ArmCost u (fun t => U.primitive t x)

theorem area_unit (hx : PolyMoments μ x) (hy : PolyMoments μ y) :
    UnitCost (U.area x y) :=
  ((U.primitive_unit hx).product (U.velocity_unit hy)).total
    (U.density_regular hx.all hy.all).continuous

theorem cubic_unit (hx : PolyMoments μ x) (hy : PolyMoments μ y) (hz : PolyMoments μ z) :
    UnitCost (U.cubic x y z) :=
  ((U.primitive_unit hx).product ((U.primitive_unit hy).product (U.velocity_unit hz))).total
    (U.triple_regular hx.all hy.all hz.all).continuous

theorem area_split (hx : PolyMoments μ x) (hy : PolyMoments μ y)
    (fx : U.Fresh u x) (fy : U.Fresh v y) :
    SplitCost (u+v) (U.defect (U.area x y)) := by
  rw [funext fun s => funext (U.area_defect hx.all hy.all s)]
  exact fx.left.product (fy.right U)

theorem area_cost (hx : PolyMoments μ x) (hy : PolyMoments μ y)
    (fx : U.Fresh u x) (fy : U.Fresh v y) (hd : 1 < d) (he : u+v ≤ d) :
    ArmCost d (U.area x y) :=
  ((U.area_split hx hy fx fy).raise he).growth (U.area_unit hx hy) hd

theorem area_replacement (hx : PolyMoments μ x) (hy : PolyMoments μ y)
    (fx : U.Fresh u x) (fy : U.Fresh v y) (hd : 0 < d) (he : d < 1) (hl : u+v ≤ d) :
    ∃ H : Hilbert μ, PolyMoments μ H ∧
      ArmCost d (fun t => U.area x y t - U.primitive t H) :=
  ((U.area_split hx hy fx fy).raise hl).replacement (U.area_unit hx hy)
    (U.area_regular hx.all hy.all).continuous.aestronglyMeasurable hd he

theorem cubic_cost (hx : PolyMoments μ x) (hy : PolyMoments μ y) (hz : PolyMoments μ z)
    (fx : U.Fresh u x) (fy : U.Fresh v y) (fz : U.Fresh w z)
    (hd : 1 < d) (hp : u+v+w ≤ d) (he : 1+max u v < d) :
    ArmCost d (U.cubic x y z) := by
  have ha := U.area_cost hy hz fy fz (show 1 < d-u by linarith [le_max_left u v])
    (by linarith)
  have hb := U.area_cost hx hz fx fz (show 1 < d-v by linarith [le_max_right u v])
    (by linarith)
  refine SplitCost.growth (U := U) ?_ (U.cubic_unit hx hy hz) hd
  rw [funext fun s => funext (U.cubic_defect hx.all hy.all hz.all s)]
  exact ((fx.left.product (ha.right U)).raise (by linarith)).add
    (((fy.left.product (hb.right U)).raise (by linarith)).add
      (((fx.left.product fy.left).product (fz.right U)).raise hp))

end Flow

end QINilpotent.PaperI.Areas
