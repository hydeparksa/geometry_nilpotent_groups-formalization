module

public import QINilpotent.PaperI.MotionLog.Layers

/-! Subtracting half the marking bracket puts the discrepancy in the second increment law. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
variable {N : Submodule ℝ M} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}

noncomputable def corrected (p : M →ₗ[ℝ] U) (q : Dual ℝ M) (B : U →ₗ[ℝ] Dual ℝ U)
    (a : U) (z : M) := q z - (1/2 : ℝ) * B a (p z)

namespace LayerPair
variable (h : LayerPair d N p q B) {x y : M}
include D h

theorem equation (hx : x ∈ N) (hy : y ∈ N) (a b : U) :
    corrected p q B (a+b) (d.product (x,y)) =
      corrected p q B a x + corrected p q B b y +
      B (p x - a + (1/2 : ℝ) • a) b + (1/2 : ℝ) * B (p x - a) (p y - b) := by
  unfold corrected
  rw [h.first D hx hy,h.second D hx hy]
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,h.skew b (p x)]
  ring

end LayerPair

end QINilpotent.PaperI.Scaling
