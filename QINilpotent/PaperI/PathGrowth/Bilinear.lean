module

public import QINilpotent.PaperI.PathGrowth.Fields

/-! Products of fields measured in different powers add the two exponents. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {x y : I → Ω → E} {z : I → Ω → F}

namespace Growth

theorem bilinear [FiniteDimensional ℝ E] {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (h : Growth μ r a x) (k : Growth μ r b z) (B : E →ₗ[ℝ] F →ₗ[ℝ] Z) :
    Growth μ r (a+b) (fun i ω => B (x i ω) (z i ω)) := by
  let e := Module.finBasis ℝ E
  intro l
  have he (u : E) (v : F) : l (B u v) =
      ∑ j, e.coord j u * l (B (e j) v) := by
    conv => lhs; rw [← e.sum_repr u]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rfl
  conv => arg 4; ext i ω; rw [he]
  refine WithPower.sum _ (x := fun j i ω => e.coord j (x i ω) * l (B (e j) (z i ω))) ?_
  exact fun j _ => (h (e.coord j)).mul (k (l.comp (B (e j))))

theorem apply [FiniteDimensional ℝ E] {B : I → Ω → E →ₗ[ℝ] F}
    (h : Growth μ r a B) (k : Growth μ r b x) :
    Growth μ r (a+b) (fun i ω => B i ω (x i ω)) := by
  rw [add_comm]
  exact k.bilinear h (LinearMap.id.flip)

theorem bracket {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {u v : I → Ω → H} (h : Growth μ r a u) (k : Growth μ r b v) :
    Growth μ r (a+b) (fun i ω => ⁅u i ω,v i ω⁆) := h.bilinear k (Mark.bracket H)

end Growth

end QINilpotent.PaperI.Detection
