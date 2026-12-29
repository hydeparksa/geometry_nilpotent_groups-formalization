module

public import QINilpotent.PaperI.IntrinsicTriple.Common

/-! In the fourth component, evaluation on the stable first slot also factors through the second layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)
variable {D : Type*} [AddCommGroup D] [Module ℝ D]
    (P : Piece (third N) (fourth N) Z) (Q : Piece (fourth N) (fifth N) D)
    {E : Submodule ℝ U}
variable {c : H} (hc : c ∈ N) (hz : V.p c ∈ (tensor V P.p).common)

open LieSubmodule

include hc hz T in
theorem common_third {z : H} (hw : z ∈ third N) : ⁅c,z⁆ ∈ fifth N := by
  refine lie_in (bracket H c) ?_ hw
  intro a ha w hw
  rw [bracket_apply,leibniz_lie]
  exact (fifth N).add_mem (common_four V T P hc hz ha hw)
    (lie_mem_lie ha (common_outside V T P hc hz hw))

theorem reads_fourth (he : E ≤ (tensor V P.p).common) :
    Reads (tensor V Q.p) (beta V T) (pairing V T Q.p) E := by
  apply reads
  intro x hx a ha
  have hh : V.p (V.s x) ∈ (tensor V P.p).common := by rw [V.inv]; exact he hx
  exact Q.kill _ (common_third V T P (V.mem x) hh ha)

include T hc in
theorem fourth_inside {a b : H} (ha : a ∈ N) (hb : b ∈ N)
    (he : V.p b ∈ (tensor V P.p).common) {x : H} (hx : x ∈ N) :
    ⁅x,⁅a,⁅b,c⁆⁆⁆ ∈ fifth N := by
  exact lie_mem_lie hx (common_pair V T P hb he hc ha)

end QINilpotent.PaperI.Detection
