module

public import QINilpotent.PaperI.Ambiguity.Difference

/-! Such changes compose by addition. Ordinary agreement forces the extra containment. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {B B' B'' : L ≃ₗ⁅ℝ⁆ H}

structure Shear (N : LieIdeal ℝ H) (B B' : L ≃ₗ⁅ℝ⁆ H) (D : LieDerivation ℝ H H) : Prop where
  formula : ∀ x, B' (B.symm x) = x + D x
  image : ∀ x, D x ∈ second N
  kills : ∀ x ∈ second N, D x = 0

namespace Shear
variable {D E : LieDerivation ℝ H H} (h : Shear N B B' D)
include h

theorem on_source (a : L) : B' a = B a + D (B a) := by
  simpa only [B.symm_apply_apply] using h.formula (B a)

theorem unique (g : Shear N B B' E) : D = E := by
  apply LieDerivation.ext
  intro x
  exact add_left_cancel ((h.formula x).symm.trans (g.formula x))

theorem compose (g : Shear N B' B'' E) : Shear N B B'' (D + E) := by
  constructor
  · intro x
    rw [g.on_source,h.formula,map_add,g.kills _ (h.image x),add_zero,add_assoc]
    rfl
  · intro x
    exact (second N).add_mem (h.image x) (g.image x)
  · intro x hx
    change D x + E x = 0
    rw [h.kills _ hx,g.kills _ hx,zero_add]

theorem ordinary (same : ∀ a, (layer H 2).mkQ (B a) = (layer H 2).mkQ (B' a)) (x : H) :
    D x ∈ second N ⊓ layer H 2 := by
  refine ⟨h.image _,?_⟩
  have he := same (B.symm x)
  rw [B.apply_symm_apply,h.formula,map_add] at he
  exact (Submodule.Quotient.mk_eq_zero _).mp (add_left_cancel ((add_zero _).trans he)).symm

end Shear

end QINilpotent.PaperI.Ambiguity
