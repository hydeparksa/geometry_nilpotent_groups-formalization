module

public import QINilpotent.PaperI.AreaStationary.Split

/-! Growth of the full density from the change of base point alone, including the cost of the longest possible arm. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {a d u v w r s l m : ℝ} {S : Action G (Hilbert μ)} {σ : DyadicLaw G}
    {x y z : Hilbert μ} {f k : G → Hilbert μ}
    [IsProbabilityMeasure μ] {F : ℕ → G → Hilbert μ}
namespace IncomingCost

variable [IsTopologicalGroup G] (h : IncomingCost e σ S X a d f)
    (I : Letter e σ S X a) (hc : Continuous f) (hf : BoxCost u (sample σ f))

include h I hc hf

theorem growth (ha : 0 < a) (hd : a < d) : ArmCost (d/a) (based e X f) :=
  (h.split I hc ha (div_nonneg (ha.trans hd).le ha.le) (le_of_eq (mul_div_cancel₀ d ha.ne').symm)).growth
    (hf.based_unit hc e X) ((one_lt_div ha).mpr hd)

theorem line (ha : 0 < a) (hd : a < d) :
    LineCost e X (d-a) (sample σ f) := by
  refine LineCost.of_profile (A := fun n g => along e X f (σ.act n g))
    (fun n g t => ?_) (fun B hB => ?_)
  · rw [sample,map_mul,I.dilation,along]
  have hb := ((h.growth I hc hf ha hd).fresh I.nonneg I.spatial B
    (fun n g => σ.act n g)).raise (d := d) (le_of_eq (mul_div_cancel₀ d ha.ne'))
  exact ((h B hB).add hb).congr fun _ _ _ => sub_add_cancel _ _

end IncomingCost

end QINilpotent.PaperI.Areas
