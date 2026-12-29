module

public import QINilpotent.PaperI.MotionRay.Second

/-! Rescaling a letter multiplies all its physical powers by its weight. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : ℝ → Ω → ℝ} {a b h : ℝ}

theorem FieldCost.reparametrise (hx : FieldCost μ a x) (hb : 0 ≤ b) :
    FieldCost μ (b*a) (fun r : ℝ => x (r^b)) :=
  ⟨fun _ => hx.all _,hx.cost.reparametrise hb⟩

theorem ModCost.reparametrise {U : Type*} [AddCommGroup U] [Module ℝ U]
    {M : Submodule ℝ U} {v : ℝ → Ω → U} (hv : ModCost μ a M v) (hb : 0 ≤ b) :
    ModCost μ (b*a) M (fun r : ℝ => v (r^b)) :=
  fun l hl => (hv l hl).reparametrise hb

end QINilpotent.PaperI.Scaling
