module

public import QINilpotent.PaperI.PathGrowth.Bilinear

/-! Uniform bounds at the bottom of the bisection. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {x y : I → Ω → E} {z : I → Ω → F}

def LocalGrowth (μ : Measure Ω) (r : I → ℝ) (x : I → Ω → E) :=
  Growth μ (fun _ : {i // r i ≤ 2} => 0) 0 (fun i => x i.val)

theorem Growth.short (h : Growth μ r a x) : LocalGrowth μ r x := by
  intro l
  obtain ⟨K,hK,k⟩ := (h l).estimate
  refine ⟨fun i => (h l).all i.val,_,hK.scale (by positivity : 0 ≤ (2 : ℝ) ^ a),
    fun i R _ _ p hp ht => ?_⟩
  rw [Real.rpow_zero,mul_one,mul_comm]
  exact k i.val 2 (by norm_num) i.property p hp ht

namespace LocalGrowth

theorem linear (h : LocalGrowth μ r x) (A : E →ₗ[ℝ] F) :
    LocalGrowth μ r (fun i ω => A (x i ω)) := Growth.linear h A

theorem sub (h : LocalGrowth μ r x) (k : LocalGrowth μ r y) :
    LocalGrowth μ r (fun i ω => x i ω - y i ω) := Growth.sub h k

theorem add (h : LocalGrowth μ r x) (k : LocalGrowth μ r y) :
    LocalGrowth μ r (fun i ω => x i ω + y i ω) := Growth.add h k

end LocalGrowth

end QINilpotent.PaperI.Detection
