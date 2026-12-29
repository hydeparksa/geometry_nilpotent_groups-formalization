module

public import QINilpotent.PaperI.IntrinsicTriple.Factor

/-! A common-kernel input in a triple forces the actual bracket into the fourth term. -/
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

include hc hz T

theorem common_outside {w : H} (hw : w ∈ second N) : ⁅c,w⁆ ∈ fourth N := by
  refine lie_in (bracket H c) ?_ hw
  intro a ha b hb
  apply (P.zero _ (lie_mem_lie hc (lie_mem_lie ha hb))).mp
  rw [← third_proj V T P hc ha hb]
  exact (tensor V P.p).mem_first.mp ((tensor V P.p).common_le_first hz) _ _

theorem common_pair {a x : H} (ha : a ∈ N) (hx : x ∈ N) :
    ⁅x,⁅c,a⁆⁆ ∈ fourth N := by
  apply (P.zero _ (lie_mem_lie hx (lie_mem_lie hc ha))).mp
  rw [← third_proj V T P hx hc ha]
  exact (tensor V P.p).middle_zero hz _ _

theorem common_four {a w : H} (ha : a ∈ N) (hw : w ∈ second N) :
    ⁅⁅c,a⁆,w⁆ ∈ fifth N := by
  refine lie_in (bracket H ⁅c,a⁆) ?_ hw
  intro x hx y hy
  rw [bracket_apply,← lie_skew,lie_lie]
  exact (fifth N).neg_mem ((fifth N).sub_mem
    (lie_mem_lie hx (common_pair V T P hc hz ha hy))
    (lie_mem_lie hy (common_pair V T P hc hz ha hx)))

end QINilpotent.PaperI.Detection
