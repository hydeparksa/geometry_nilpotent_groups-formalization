module

public import QINilpotent.PaperI.IntrinsicTriple.Factor
public import QINilpotent.PaperI.LiftGraph.Central

/-! The vector-valued first kernel agrees with the centraliser of the
second term, on all lifts. Identification of the third piece with its
ideal uses exactly the vanishing of the fourth term. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels
open Mark Detection Scaling LieSubmodule

variable {M U Z : Type*} [LieRing M] [LieAlgebra ℝ M]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (P : Piece (third I) (fourth I) Z)

theorem joint_iff (flat : fourth I = ⊥) {x : M} (hx : x ∈ I) :
    V.p x ∈ (tensor V P.p).first ↔ ∀ z ∈ second I, ⁅x,z⁆ = 0 := by
  let W := Piece.standard (third_le I)
  constructor
  · intro h
    apply kill_bracket (bracket M x) I I
    intro y hy z hz
    have hz' := (P.zero _ (lie_mem_lie hx (lie_mem_lie hy hz))).mp
      ((third_proj V W P hx hy hz).symm.trans ((tensor V P.p).mem_first.mp h _ _))
    rwa [flat,LieSubmodule.mem_bot] at hz'
  intro h
  apply (tensor V P.p).mem_first.mpr
  intro y z
  have he := third_proj V W P hx (V.mem y) (V.mem z)
  rwa [V.inv,V.inv,h _ (lie_mem_lie (V.mem y) (V.mem z)),map_zero] at he

theorem central_fourth (hc : Central I) : fourth I = ⊥ :=
  eq_bot_iff.mpr ((LieSubmodule.lie_le_iff _ _ _).mpr fun a _ z hz =>
    (LieSubmodule.mem_bot _).mpr (hc a z hz))

end Kernels

end QINilpotent.PaperI
