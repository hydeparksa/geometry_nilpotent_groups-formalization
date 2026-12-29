module

public import QINilpotent.PaperI.Ambiguity.Symmetric

/-! Subtracting the identity from a change of lift gives a Lie derivation when the second term is abelian. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B B' : L ≃ₗ⁅ℝ⁆ H)

noncomputable def delta : H →ₗ[ℝ] H :=
  (B.symm.trans B').toLinearEquiv.toLinearMap - LinearMap.id

theorem delta_apply (x : H) : delta B B' x = B' (B.symm x) - x := rfl

theorem delta_on (a : L) : delta B B' (B a) = B' a - B a := by
  rw [delta_apply,B.symm_apply_apply]

variable (hc : Central N) (mem : ∀ x, delta B B' x ∈ second N)
include hc mem

theorem leibniz (x y : H) :
    delta B B' ⁅x,y⁆ = ⁅x,delta B B' y⁆ - ⁅y,delta B B' x⁆ := by
  have he (z : H) : B' (B.symm z) = z + delta B B' z := by rw [delta_apply,add_sub_cancel]
  rw [delta_apply,B.symm.map_lie,B'.map_lie,he,he,add_lie,lie_add,lie_add,
    hc.commute (mem x) (mem y),← lie_skew y (delta B B' x)]
  abel

theorem on_bracket {x y : H} (hx : x ∈ N) (hy : y ∈ N) :
    delta B B' ⁅x,y⁆ ∈ third N := by
  rw [leibniz B B' hc mem]
  exact (third N).sub_mem (LieSubmodule.lie_mem_lie hx (mem y))
    (LieSubmodule.lie_mem_lie hy (mem x))

noncomputable def derivation (hc : Central N) (mem : ∀ x, delta B B' x ∈ second N) :
    LieDerivation ℝ H H := ⟨delta B B',leibniz B B' hc mem⟩

end QINilpotent.PaperI.Ambiguity
