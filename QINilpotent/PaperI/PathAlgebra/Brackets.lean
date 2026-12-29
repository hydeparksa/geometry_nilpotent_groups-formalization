module

public import QINilpotent.PaperI.PathAlgebra.Levels

/-! Vanishing in the other slots follows from Jacobi. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule LieSubmodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)
    {C : Submodule ℝ U}
variable {V q} (h : Fast V q C) {x y a b c : H}
include h

theorem Fast.high {z : H} (hz : z ∈ fourth N) : z ∈ silentThree N q :=
  ⟨fourth_le N hz,fun _ ha => h.stop _ (lie_mem_lie ha hz)⟩

theorem Fast.above {z : H} (hz : z ∈ third N) : z ∈ silentTwo N q :=
  ⟨third_le N hz,fun _ ha => h.high (lie_mem_lie ha hz)⟩

theorem Fast.flip (hc : c ∈ N) (hz : V.p c ∈ C) (hx : x ∈ N) :
    ⁅x,c⁆ ∈ silentTwo N q := by
  rw [← lie_skew]
  exact (silentTwo N q).neg_mem (h.pair c hc hz _ hx)

theorem Fast.middle (hc : c ∈ N) (hz : V.p c ∈ C) (hx : x ∈ second N) :
    ⁅c,x⁆ ∈ silentThree N q := by
  refine ⟨lie_mem_lie hc hx,fun y hy => ?_⟩
  rw [leibniz_lie,map_add,← lie_skew ⁅y,c⁆ x,map_neg,silent_bracket q hx (h.flip hc hz hy),
    h.last c hc hz _ (lie_mem_lie hy hx),neg_zero,zero_add]

theorem Fast.early (hc : c ∈ N) (hz : V.p c ∈ C) (hx : x ∈ second N) :
    ⁅x,c⁆ ∈ silentThree N q := by
  rw [← lie_skew]
  exact (silentThree N q).neg_mem (h.middle hc hz hx)

theorem Fast.high_pair (hx : x ∈ second N) (hy : y ∈ second N) :
    ⁅x,y⁆ ∈ silentThree N q := h.high (two_left hx hy)

end QINilpotent.PaperI.Detection
