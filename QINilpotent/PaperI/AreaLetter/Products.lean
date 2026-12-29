module

public import QINilpotent.PaperI.AreaLetter.Velocity

/-! Partial primitives for area and cubic densities on the unit box. -/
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

namespace Letter
variable (I : Letter e σ S X a)

variable [IsProbabilityMeasure μ]

theorem area (hx : All x) (hy : All y) (hf : Velocity e S X f x)
    (b : BoxCost u (sample σ f)) (fy : I.flow.Fresh v y)
    (hA : ArmCost w (I.flow.area x y)) (hi : u+a*v ≤ d) (he : a*w ≤ d) :
    LineCost e X (d-a) (fun n g => product (sample σ f n g) (shifted σ S y n g)) := by
  let A (n : ℕ) (g : G) (t : ℝ) :=
    product (incoming S I.flow (σ.act n g) (sample σ f n g) x t) (S.T (σ.act n g) (I.flow.T t y))
  refine LineCost.of_profile (A := A) (a := a) (fun n g t => ?_) (fun B hK => ?_)
  · rw [I.profile hf,I.orbit]
  · exact areaOn_cost I.spatial I.flow _ I.nonneg hx hy (b B hK) fy hA hi he

theorem cubic (hx : All x) (hy : All y) (hz : All z) (hf : Velocity e S X f x)
    (hk : Velocity e S X k y) (bf : BoxCost u (sample σ f)) (bk : BoxCost v (sample σ k))
    (fz : I.flow.Fresh w z) (hA : ArmCost r (I.flow.area y z))
    (hB : ArmCost s (I.flow.area x z)) (hC : ArmCost l (I.flow.cubic x y z))
    (hc : a*l ≤ d) (hi : u+a*r ≤ d) (hj : v+a*s ≤ d) (he : u+v+a*w ≤ d) :
    LineCost e X (d-a) (fun n g =>
      product (sample σ f n g) (product (sample σ k n g) (shifted σ S z n g))) := by
  let A (n : ℕ) (g : G) (t : ℝ) :=
    product (incoming S I.flow (σ.act n g) (sample σ f n g) x t)
      (product (incoming S I.flow (σ.act n g) (sample σ k n g) y t)
        (S.T (σ.act n g) (I.flow.T t z)))
  refine LineCost.of_profile (A := A) (a := a) (fun n g t => ?_) (fun B hK => ?_)
  · rw [I.profile hf,I.profile hk,I.orbit]
  · exact cubicOn_cost I.spatial I.flow _ I.nonneg hx hy hz
      (bf B hK) (bk B hK) fz hA hB hC hc hi hj he

end Letter

end QINilpotent.PaperI.Areas
