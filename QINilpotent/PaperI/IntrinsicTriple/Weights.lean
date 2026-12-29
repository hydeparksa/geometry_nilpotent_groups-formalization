module

public import QINilpotent.PaperI.IntrinsicTriple.Layers

/-! Two extra brackets increase the intrinsic degree by two. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)

open LieSubmodule

theorem lie_in {I J R : LieIdeal ℝ H} (p : H →ₗ[ℝ] H)
    (test : ∀ a ∈ I, ∀ b ∈ J, p ⁅a,b⁆ ∈ R) {x : H} (hx : x ∈ ⁅I,J⁆) : p x ∈ R := by
  suffices hi : (⁅I,J⁆ : LieIdeal ℝ H).toSubmodule ≤ R.toSubmodule.comap p from hi hx
  rw [lieIdeal_oper_eq_linear_span',span_le]
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact test a ha b hb

theorem two_left {I : LieIdeal ℝ H} {x y : H} (hx : x ∈ second N) (hy : y ∈ I) :
    ⁅x,y⁆ ∈ (⁅N,⁅N,I⁆⁆ : LieIdeal ℝ H) := by
  refine lie_in ((bracket H).flip y) ?_ hx
  intro a ha b hb
  change ⁅⁅a,b⁆,y⁆ ∈ _
  rw [lie_lie]
  exact (⁅N,⁅N,I⁆⁆ : LieIdeal ℝ H).sub_mem (lie_mem_lie ha (lie_mem_lie hb hy))
    (lie_mem_lie hb (lie_mem_lie ha hy))

end QINilpotent.PaperI.Detection
